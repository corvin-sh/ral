use crate::scope::{RequestScope, ScopeError};
use crate::{typed_value, Field};
use hyper::body::Bytes;
use reqwest::blocking::Client;
use reqwest::{Method, Url};
use std::io::Read;
use std::net::{IpAddr, SocketAddr};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TransportOutcome {
    DeniedDestination,
    DeniedRedirect,
    CircuitOpen,
    QueueFull,
    Cancelled,
    DeadlineExceeded,
    ResponseTooLarge,
    InvalidResponse,
    RemoteStatus(u16),
    /// A request may have reached the remote endpoint. Never retry a non-idempotent effect.
    OutcomeUnknown,
}

pub struct Destination<'a> {
    pub host: &'a str,
    pub port: u16,
    pub tls: bool,
    /// Explicit operator-approved pinned addresses; empty means deny.
    pub approved_addresses: Vec<IpAddr>,
    pub max_response_bytes: usize,
    pub max_in_flight: usize,
    pub max_waiters: usize,
    pub breaker_threshold: u32,
    pub breaker_cooldown: Duration,
}

pub struct OutboundRequest<'a> {
    pub method: Method,
    pub path: &'a str,
    pub body: Bytes,
    pub response_fields: &'a [Field],
    pub traceparent: Option<&'a str>,
}

#[derive(Debug)]
pub struct OutboundResponse {
    pub status: u16,
    /// Strictly decoded using the declared field schema (no extra, missing or duplicate fields).
    pub fields: Vec<typed_value::TypedValue>,
}

#[derive(Default)]
struct State {
    in_flight: usize,
    waiters: usize,
    consecutive_failures: u32,
    open_until: Option<Instant>,
    probing: bool,
}

pub struct OutboundClient<'a> {
    destination: Destination<'a>,
    transport: Client,
    state: Mutex<State>,
    wake: Condvar,
}

struct Permit<'a>(&'a OutboundClient<'a>);

impl Drop for Permit<'_> {
    fn drop(&mut self) {
        let mut state = self.0.state.lock().unwrap();
        state.in_flight -= 1;
        self.0.wake.notify_one();
    }
}

impl<'a> OutboundClient<'a> {
    pub fn new(destination: Destination<'a>) -> Result<Self, TransportOutcome> {
        let host = destination.host;
        if host.is_empty()
            || host.len() > 253
            || !host.is_ascii()
            || host
                .bytes()
                .any(|b| !(b.is_ascii_alphanumeric() || b == b'.' || b == b'-'))
            || destination.port == 0
            || destination.approved_addresses.is_empty()
            || destination.max_response_bytes == 0
            || destination.max_in_flight == 0
            || destination.breaker_threshold == 0
            || destination.breaker_cooldown.is_zero()
            || (!destination.tls && !destination.approved_addresses.iter().all(IpAddr::is_loopback))
        {
            return Err(TransportOutcome::DeniedDestination);
        }
        // The only resolver is installed once, before accepting requests.
        // Per-attempt timeouts are then set on requests without rebuilding the
        // TLS/client pool or consulting DNS/proxies on retries.
        let transport = Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .no_proxy()
            .user_agent("ral-runtime/0.1")
            .resolve(
                host,
                SocketAddr::new(destination.approved_addresses[0], destination.port),
            )
            .build()
            .map_err(|_| TransportOutcome::DeniedDestination)?;
        Ok(Self {
            destination,
            transport,
            state: Mutex::new(State::default()),
            wake: Condvar::new(),
        })
    }

    fn permit(&self, scope: &RequestScope) -> Result<Permit<'_>, TransportOutcome> {
        let mut state = self.state.lock().unwrap();
        if state.in_flight == self.destination.max_in_flight {
            if state.waiters >= self.destination.max_waiters {
                return Err(TransportOutcome::QueueFull);
            }
            state.waiters += 1;
            let result = loop {
                if let Err(error) = scope.check() {
                    break Err(scope_outcome(error));
                }
                if state.in_flight < self.destination.max_in_flight {
                    break Ok(());
                }
                let remaining = match scope.remaining() {
                    Ok(remaining) => remaining,
                    Err(error) => break Err(scope_outcome(error)),
                };
                let (next, _) = self
                    .wake
                    .wait_timeout(state, remaining.min(Duration::from_millis(25)))
                    .unwrap();
                state = next;
            };
            state.waiters -= 1;
            result?;
        }
        scope.check().map_err(scope_outcome)?;
        state.in_flight += 1;
        Ok(Permit(self))
    }

    fn begin_attempt(&self) -> Result<(), TransportOutcome> {
        let mut state = self.state.lock().unwrap();
        match state.open_until {
            Some(until) if Instant::now() < until => return Err(TransportOutcome::CircuitOpen),
            Some(_) if state.probing => return Err(TransportOutcome::CircuitOpen),
            Some(_) => state.probing = true,
            None => {}
        }
        Ok(())
    }

    fn record(&self, failed: bool) {
        let mut state = self.state.lock().unwrap();
        state.probing = false;
        if failed {
            state.consecutive_failures = state.consecutive_failures.saturating_add(1);
            if state.consecutive_failures >= self.destination.breaker_threshold {
                state.open_until = Instant::now().checked_add(self.destination.breaker_cooldown);
            }
        } else {
            state.consecutive_failures = 0;
            state.open_until = None;
        }
    }

    pub fn send(
        &self,
        scope: &RequestScope,
        request: &OutboundRequest<'_>,
        max_attempts: usize,
    ) -> Result<OutboundResponse, TransportOutcome> {
        if max_attempts == 0
            || request.path.is_empty()
            || !request.path.starts_with('/')
            || request.path.starts_with("//")
            || request.path.contains('#')
            || request.path.contains('?')
            || request.path.bytes().any(|b| b.is_ascii_control())
            || !matches!(request.method.as_str(), "GET" | "HEAD" | "POST")
            || (request.method != Method::POST && !request.body.is_empty())
        {
            return Err(TransportOutcome::DeniedDestination);
        }
        // No untrusted request URI may change authority: only the path is set on a fixed origin.
        let _permit = self.permit(scope)?;
        let mut url = Url::parse(&format!(
            "{}://{}:{}/",
            if self.destination.tls { "https" } else { "http" },
            self.destination.host,
            self.destination.port
        ))
        .map_err(|_| TransportOutcome::DeniedDestination)?;
        url.set_path(request.path);
        let repeatable = matches!(request.method.as_str(), "GET" | "HEAD");
        for attempt in 0..max_attempts {
            self.begin_attempt()?;
            let outcome = self.one_attempt(scope, request, &url);
            self.record(matches!(
                &outcome,
                Err(TransportOutcome::OutcomeUnknown | TransportOutcome::DeadlineExceeded)
            ));
            match outcome {
                Err(TransportOutcome::OutcomeUnknown) if repeatable && attempt + 1 < max_attempts => continue,
                other => return other,
            }
        }
        unreachable!("nonzero attempts always return")
    }

    fn one_attempt(
        &self,
        scope: &RequestScope,
        request: &OutboundRequest<'_>,
        url: &Url,
    ) -> Result<OutboundResponse, TransportOutcome> {
        let remaining = scope.remaining().map_err(scope_outcome)?;
        // A client-created resolver fixes the approved address, while the
        // configured hostname remains the certificate verification identity.
        let mut outgoing = self
            .transport
            .request(request.method.clone(), url.clone())
            .timeout(remaining);
        if request.method == Method::POST {
            outgoing = outgoing
                .body(request.body.clone())
                .header("Content-Type", "application/json");
        }
        if let Some(trace) = request.traceparent {
            outgoing = outgoing.header("traceparent", trace);
        }
        outgoing = outgoing.header("X-Request-Id", scope.correlation());
        let mut response = outgoing.send().map_err(|_| {
            scope
                .check()
                .err()
                .map(scope_outcome)
                .unwrap_or(TransportOutcome::OutcomeUnknown)
        })?;
        scope.check().map_err(scope_outcome)?;
        if response.status().is_redirection() {
            return Err(TransportOutcome::DeniedRedirect);
        }
        let status = response.status().as_u16();
        if !response.status().is_success() {
            return Err(TransportOutcome::RemoteStatus(status));
        }
        // HEAD is exclusively the declared readiness probe: success means this
        // pinned origin accepted the safe probe, not that its effects are atomic.
        if request.method == Method::HEAD {
            scope.check().map_err(scope_outcome)?;
            return Ok(OutboundResponse {
                status,
                fields: Vec::new(),
            });
        }
        if !response
            .headers()
            .get(reqwest::header::CONTENT_TYPE)
            .and_then(|value| value.to_str().ok())
            .is_some_and(|content_type| {
                content_type
                    .split(';')
                    .next()
                    .is_some_and(|ty| ty.trim() == "application/json")
            })
        {
            return Err(TransportOutcome::InvalidResponse);
        }
        let cap = self.destination.max_response_bytes;
        if response.content_length().is_some_and(|size| size > cap as u64) {
            return Err(TransportOutcome::ResponseTooLarge);
        }
        let mut bytes = Vec::with_capacity(cap.min(4096));
        response
            .by_ref()
            .take(cap.saturating_add(1) as u64)
            .read_to_end(&mut bytes)
            .map_err(|_| {
                scope
                    .check()
                    .err()
                    .map(scope_outcome)
                    .unwrap_or(TransportOutcome::OutcomeUnknown)
            })?;
        scope.check().map_err(scope_outcome)?;
        if bytes.len() > cap {
            return Err(TransportOutcome::ResponseTooLarge);
        }
        let fields =
            typed_value::decode_json(&bytes, request.response_fields).map_err(|_| TransportOutcome::InvalidResponse)?;
        Ok(OutboundResponse { status, fields })
    }
}

fn scope_outcome(error: ScopeError) -> TransportOutcome {
    match error {
        ScopeError::Cancelled => TransportOutcome::Cancelled,
        ScopeError::DeadlineExceeded => TransportOutcome::DeadlineExceeded,
    }
}

#[cfg(test)]
mod tests;
