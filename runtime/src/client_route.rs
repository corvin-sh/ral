use crate::outbound::{Destination, OutboundClient, OutboundRequest, TransportOutcome};
use crate::scope::RequestScope;
use crate::{typed_value, validate_fields, Failure, Field, BODY_LIMIT};
use hyper::body::Bytes;
use reqwest::Method;
use serde_json::Value;
use std::net::IpAddr;
use std::time::Duration;

pub struct ClientSpec {
    pub name: &'static str,
    pub host: &'static str,
    pub port: u16,
    pub timeout_ms: u64,
    pub tls: bool,
    pub path: &'static str,
    pub method: &'static str,
    /// Explicit HEAD endpoint on the same pinned origin. None fails closed at readiness.
    pub readiness_path: Option<&'static str>,
    pub allowed_roles: &'static [i64],
    pub request: &'static [Field],
    pub response: &'static [Field],
}

pub struct ClientRoutes {
    specs: &'static [ClientSpec],
    clients: Vec<OutboundClient<'static>>,
}

impl ClientRoutes {
    pub fn new(specs: &'static [ClientSpec]) -> Result<Self, String> {
        if specs.is_empty() {
            return Ok(Self {
                specs,
                clients: Vec::new(),
            });
        }
        let raw = std::env::var("RAL_HTTP_APPROVED_IPS").map_err(|_| {
            "clients require operator-set RAL_HTTP_APPROVED_IPS; no implicit network authority".to_owned()
        })?;
        let addresses = raw
            .split(',')
            .map(|item| {
                item.trim()
                    .parse::<IpAddr>()
                    .map_err(|_| "invalid RAL_HTTP_APPROVED_IPS address".to_owned())
            })
            .collect::<Result<Vec<_>, _>>()?;
        if addresses.is_empty() {
            return Err("empty RAL_HTTP_APPROVED_IPS denies all clients".into());
        }
        let mut names = std::collections::HashSet::new();
        let mut clients = Vec::with_capacity(specs.len());
        for spec in specs {
            if !names.insert(spec.name)
                || spec.path.is_empty()
                || !spec.path.starts_with('/')
                || spec.path.starts_with("//")
                || spec.path.contains('?')
                || spec.path.contains('#')
                || spec.readiness_path.is_some_and(|path| {
                    path.is_empty()
                        || !path.starts_with('/')
                        || path.starts_with("//")
                        || path.contains('?')
                        || path.contains('#')
                })
                || !matches!(spec.method, "GET" | "POST")
                || (spec.method == "GET" && !spec.request.is_empty())
                || spec.timeout_ms == 0
                || spec.timeout_ms > 30_000
                || spec.allowed_roles.is_empty()
                || spec.allowed_roles.iter().any(|role| *role < 0)
                || spec.response.is_empty()
                || spec.request.len() > BODY_LIMIT
                || spec.response.len() > BODY_LIMIT
            {
                return Err(format!("invalid HTTP client descriptor: {}", spec.name));
            }
            validate_fields(spec.request, false)?;
            validate_fields(spec.response, false)?;
            let destination = Destination {
                host: spec.host,
                port: spec.port,
                tls: spec.tls,
                approved_addresses: addresses.clone(),
                max_response_bytes: BODY_LIMIT,
                max_in_flight: 8,
                max_waiters: 16,
                breaker_threshold: 3,
                breaker_cooldown: Duration::from_secs(5),
            };
            let client =
                OutboundClient::new(destination).map_err(|_| format!("HTTP destination denied: {}", spec.name))?;
            clients.push(client);
        }
        Ok(Self { specs, clients })
    }

    /// A declared dependency must expose an explicit safe HEAD probe. Probe
    /// failures never expose destination, response bytes or authorization data.
    pub fn readiness(&self, scope: &RequestScope) -> Result<(), Failure> {
        for (spec, client) in self.specs.iter().zip(&self.clients) {
            let path = spec
                .readiness_path
                .ok_or_else(|| Failure::new(503, "not_ready", "declared dependency has no readiness probe"))?;
            let local = scope.child(Duration::from_millis(spec.timeout_ms.min(500)));
            let request = OutboundRequest {
                method: Method::HEAD,
                path,
                body: Bytes::new(),
                response_fields: &[],
                traceparent: None,
            };
            client
                .send(&local, &request, 1)
                .map_err(|_| Failure::new(503, "not_ready", "declared dependency readiness probe failed"))?;
        }
        Ok(())
    }

    pub fn dispatch(
        &self,
        scope: &RequestScope,
        method: &tiny_http::Method,
        route: &str,
        body: &[u8],
        traceparent: Option<&str>,
        authorize: impl FnOnce(&ClientSpec) -> Result<(), Failure>,
    ) -> Result<(u16, Value), Failure> {
        let name = route
            .strip_prefix("/@client/")
            .filter(|s| !s.is_empty() && !s.contains('/'))
            .ok_or_else(|| Failure::new(404, "not_found", "unknown outbound client route"))?;
        let index = self
            .specs
            .iter()
            .position(|spec| spec.name == name)
            .ok_or_else(|| Failure::new(404, "not_found", "unknown outbound client"))?;
        let spec = &self.specs[index];
        let expected = if spec.method == "GET" {
            &tiny_http::Method::Get
        } else {
            &tiny_http::Method::Post
        };
        if method != expected {
            return Err(Failure::new(405, "method_not_allowed", "client method mismatch"));
        }
        // A bearer token alone does not grant client authority. Trusted runtime
        // verifies the source-declared role and any narrowed capability first.
        authorize(spec)?;
        let request_body = if spec.method == "POST" {
            let values = typed_value::decode_json(body, spec.request)
                .map_err(|_| Failure::new(400, "invalid_input", "invalid typed client request"))?;
            serde_json::to_vec(
                &typed_value::json(spec.request, &values)
                    .map_err(|_| Failure::internal("cannot encode typed client request"))?,
            )
            .map_err(|_| Failure::internal("cannot serialize typed client request"))?
        } else {
            if !body.is_empty() {
                return Err(Failure::new(400, "invalid_input", "GET cannot have a request body"));
            }
            Vec::new()
        };
        let outbound = OutboundRequest {
            method: Method::from_bytes(spec.method.as_bytes()).expect("validated client method"),
            path: spec.path,
            body: Bytes::from(request_body),
            response_fields: spec.response,
            traceparent,
        };
        let local_scope = scope.child(Duration::from_millis(spec.timeout_ms));
        let response = self.clients[index]
            .send(&local_scope, &outbound, if spec.method == "GET" { 2 } else { 1 })
            .map_err(map_transport)?;
        Ok((
            200,
            typed_value::json(spec.response, &response.fields)
                .map_err(|_| Failure::internal("cannot encode typed client response"))?,
        ))
    }
}

fn map_transport(error: TransportOutcome) -> Failure {
    let (status, code, message) = match error {
        TransportOutcome::DeniedDestination => (502, "destination_denied", "outbound destination denied"),
        TransportOutcome::DeniedRedirect => (502, "redirect_denied", "outbound redirect denied"),
        TransportOutcome::CircuitOpen => (503, "dependency_unavailable", "dependency circuit open"),
        TransportOutcome::QueueFull => (503, "dependency_busy", "dependency waiting queue full"),
        TransportOutcome::Cancelled => (499, "request_cancelled", "request cancelled"),
        TransportOutcome::DeadlineExceeded => (504, "deadline_exceeded", "request deadline exceeded"),
        TransportOutcome::ResponseTooLarge => (502, "response_too_large", "dependency response exceeds bounded limit"),
        TransportOutcome::InvalidResponse => (502, "invalid_response", "dependency response violates declared schema"),
        TransportOutcome::RemoteStatus(_) => (502, "remote_status", "dependency returned unsuccessful HTTP status"),
        TransportOutcome::OutcomeUnknown => (
            502,
            "outcome_unknown",
            "remote effect may have occurred; no unsafe retry",
        ),
    };
    Failure::new(status, code, message)
}
