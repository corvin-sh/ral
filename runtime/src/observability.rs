//! Closed, optional diagnostics. No request body, credential, arbitrary error or
//! secret-bearing string crosses this boundary. Audit is separately mandatory.
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::fs::OpenOptions;
use std::io::{Read, Write};
use std::sync::{
    mpsc::{self, SyncSender},
    LazyLock, Mutex,
};

#[derive(Clone, Copy)]
pub struct ObservedTable {
    pub table: &'static str,
    pub events: bool,
    pub audit: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceContext {
    trace_id: [u8; 16],
    span_id: [u8; 8],
    flags: u8,
}

fn decode_hex<const N: usize>(text: &str) -> Option<[u8; N]> {
    if text.len() != N * 2 {
        return None;
    }
    let mut bytes = [0; N];
    for (index, byte) in bytes.iter_mut().enumerate() {
        *byte = (text.as_bytes()[index * 2] as char).to_digit(16)? as u8 * 16
            + (text.as_bytes()[index * 2 + 1] as char).to_digit(16)? as u8;
    }
    Some(bytes)
}

fn encode_hex(bytes: &[u8]) -> String {
    let mut result = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        use std::fmt::Write;
        write!(result, "{byte:02x}").unwrap();
    }
    result
}

impl TraceContext {
    /// Only version 00, fixed-length W3C traceparent; zero identifiers are invalid.
    pub fn parse(header: &str) -> Option<Self> {
        let mut parts = header.split('-');
        if parts.next()? != "00" {
            return None;
        }
        let trace_id = decode_hex(parts.next()?)?;
        let span_id = decode_hex(parts.next()?)?;
        let flags = decode_hex::<1>(parts.next()?)?[0];
        if parts.next().is_some() || trace_id.iter().all(|b| *b == 0) || span_id.iter().all(|b| *b == 0) {
            return None;
        }
        Some(Self {
            trace_id,
            span_id,
            flags,
        })
    }

    pub fn fresh() -> std::io::Result<Self> {
        let mut trace_id = [0u8; 16];
        let mut span_id = [0u8; 8];
        let mut random = std::fs::File::open("/dev/urandom")?;
        loop {
            random.read_exact(&mut trace_id)?;
            if trace_id.iter().any(|b| *b != 0) {
                break;
            }
        }
        loop {
            random.read_exact(&mut span_id)?;
            if span_id.iter().any(|b| *b != 0) {
                break;
            }
        }
        Ok(Self {
            trace_id,
            span_id,
            flags: 1,
        })
    }

    pub fn child(&self) -> std::io::Result<Self> {
        let mut child = self.clone();
        let mut random = std::fs::File::open("/dev/urandom")?;
        loop {
            random.read_exact(&mut child.span_id)?;
            if child.span_id.iter().any(|b| *b != 0) {
                break;
            }
        }
        Ok(child)
    }

    pub fn traceparent(&self) -> String {
        format!(
            "00-{}-{}-{:02x}",
            encode_hex(&self.trace_id),
            encode_hex(&self.span_id),
            self.flags
        )
    }

    pub fn trace_id(&self) -> String {
        encode_hex(&self.trace_id)
    }
    pub fn span_id(&self) -> String {
        encode_hex(&self.span_id)
    }
}

/// Supply *all* traceparent header values, including duplicates. Invalid
/// bytes become `None` and are never silently dropped by transport adapters.
pub fn inbound_trace_values<'a>(values: impl IntoIterator<Item = Option<&'a str>>) -> Option<TraceContext> {
    let mut values = values.into_iter();
    let first = TraceContext::parse(values.next()??)?;
    if values.next().is_some() {
        return None;
    }
    Some(first)
}

pub fn inbound_trace(headers: &[tiny_http::Header]) -> Option<TraceContext> {
    inbound_trace_values(
        headers
            .iter()
            .filter(|header| header.field.equiv("traceparent"))
            .map(|header| Some(header.value.as_str())),
    )
}

pub fn outbound_trace(context: &TraceContext) -> (&'static str, String) {
    ("traceparent", context.traceparent())
}

#[derive(Default)]
struct Sample {
    requests: u64,
    failures: u64,
    active: u64,
    duration_ns_sum: u128,
    duration_buckets: [u64; 8],
}
static METRICS: LazyLock<Mutex<BTreeMap<&'static str, Sample>>> = LazyLock::new(|| Mutex::new(BTreeMap::new()));
const BUCKET_MS: [u128; 7] = [1, 5, 10, 25, 50, 100, 500];
fn metrics() -> &'static Mutex<BTreeMap<&'static str, Sample>> {
    &METRICS
}

/// Gauges are scoped to the request; collector errors never influence its result.
pub struct Span {
    table: &'static str,
    started: std::time::Instant,
    context: Option<TraceContext>,
    status: u16,
}
impl Span {
    pub fn start(table: &'static str, context: Option<TraceContext>) -> Self {
        if let Ok(mut map) = metrics().lock() {
            let gauge = &mut map.entry(table).or_default().active;
            *gauge = gauge.saturating_add(1);
        }
        Self {
            table,
            started: std::time::Instant::now(),
            context,
            status: 500,
        }
    }
    pub fn finish(&mut self, status: u16) {
        self.status = status;
    }
    pub fn context(&self) -> Option<&TraceContext> {
        self.context.as_ref()
    }
}
impl Drop for Span {
    fn drop(&mut self) {
        let nanos = self.started.elapsed().as_nanos();
        if let Ok(mut map) = metrics().lock() {
            let sample = map.entry(self.table).or_default();
            sample.active = sample.active.saturating_sub(1);
            sample.requests = sample.requests.saturating_add(1);
            sample.failures = sample.failures.saturating_add(u64::from(self.status >= 400));
            sample.duration_ns_sum = sample.duration_ns_sum.saturating_add(nanos);
            let bucket = BUCKET_MS.iter().position(|ms| nanos <= ms * 1_000_000).unwrap_or(7);
            sample.duration_buckets[bucket] = sample.duration_buckets[bucket].saturating_add(1);
        }
        if let Some(context) = self.context.as_ref() {
            emit(|| {
                json!({"type":"span", "table":self.table, "trace_id":context.trace_id(),
                "span_id":context.span_id(), "status":self.status, "duration_ns":nanos.min(u64::MAX as u128) as u64})
            });
        }
    }
}

/// Only compiler-declared names and a typed event class cross the optional
/// telemetry boundary. Row values (including tenant/owner and future secret
/// kinds), arbitrary error text, bodies and credentials cannot enter it.
pub enum Event {
    Mutation {
        table: &'static str,
        operation: &'static str,
    },
}

pub fn event(event: Event, context: Option<&TraceContext>) {
    let Event::Mutation { table, operation } = event;
    emit(|| {
        json!({"type":"event", "table":table, "operation":operation,
        "trace_id":context.map(TraceContext::trace_id)})
    });
}

// The optional collector is isolated from the request thread. A slow or
// blocked append drops telemetry at this bounded queue instead of delaying or
// changing a committed business response. Telemetry is not a durable ledger.
static COLLECTOR: LazyLock<Option<SyncSender<Value>>> = LazyLock::new(|| {
    let path = std::env::var_os("RAL_TELEMETRY_FILE")?;
    let (sender, receiver) = mpsc::sync_channel::<Value>(128);
    std::thread::Builder::new()
        .name("ral-telemetry".into())
        .spawn(move || {
            for event in receiver {
                if !std::fs::metadata(&path).is_ok_and(|metadata| metadata.is_file()) {
                    continue;
                }
                let Ok(mut file) = OpenOptions::new().append(true).open(&path) else {
                    continue;
                };
                if let Ok(mut encoded) = serde_json::to_vec(&event) {
                    encoded.push(b'\n');
                    let _ = file.write_all(&encoded);
                }
            }
        })
        .ok()?;
    Some(sender)
});

fn emit(event: impl FnOnce() -> Value) {
    if let Some(sender) = COLLECTOR.as_ref() {
        let _ = sender.try_send(event());
    }
}

pub fn snapshot() -> Value {
    let mut result = Map::new();
    if let Ok(map) = metrics().lock() {
        for (table, sample) in map.iter() {
            result.insert(
                (*table).to_owned(),
                json!({"counter":sample.requests, "failures":sample.failures,
                "gauge":sample.active, "duration_ns_sum":sample.duration_ns_sum.to_string(),
                "histogram_ms":sample.duration_buckets}),
            );
        }
    }
    Value::Object(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closed_metrics_track_live_gauge_and_completed_histogram_without_tenant_labels() {
        let mut span = Span::start("metric-contract-test", None);
        assert_eq!(snapshot()["metric-contract-test"]["gauge"], 1);
        span.finish(503);
        drop(span);
        let after = snapshot();
        let metric = &after["metric-contract-test"];
        assert_eq!(metric["counter"], 1);
        assert_eq!(metric["failures"], 1);
        assert_eq!(metric["gauge"], 0);
        assert_eq!(
            metric["histogram_ms"]
                .as_array()
                .unwrap()
                .iter()
                .map(|count| count.as_u64().unwrap())
                .sum::<u64>(),
            1
        );
        assert_eq!(metric.as_object().unwrap().len(), 5);
    }
}
