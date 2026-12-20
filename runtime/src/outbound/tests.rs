use super::*;
use crate::{Field, Kind};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;

static RESPONSE: [Field; 1] = [Field {
    name: "count",
    kind: Kind::Int { min: 0, max: 10 },
}];
const TRACE: &str = "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01";

fn client(port: u16, max_in_flight: usize, max_waiters: usize) -> OutboundClient<'static> {
    OutboundClient::new(Destination {
        host: "unresolvable.invalid",
        port,
        tls: false,
        approved_addresses: vec!["127.0.0.1".parse().unwrap()],
        max_response_bytes: 256,
        max_in_flight,
        max_waiters,
        breaker_threshold: 3,
        breaker_cooldown: Duration::from_secs(5),
    })
    .unwrap()
}

fn request(method: Method) -> OutboundRequest<'static> {
    OutboundRequest {
        method,
        path: "/effect",
        body: Bytes::from_static(br#"{"count":1}"#),
        response_fields: &RESPONSE,
        traceparent: None,
    }
}

fn read_headers(stream: &mut TcpStream) -> String {
    stream.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
    let mut bytes = Vec::new();
    let mut byte = [0u8; 1];
    while !bytes.ends_with(b"\r\n\r\n") {
        stream.read_exact(&mut byte).unwrap();
        bytes.push(byte[0]);
        assert!(bytes.len() < 8192);
    }
    String::from_utf8(bytes).unwrap()
}

fn bind() -> TcpListener {
    TcpListener::bind("127.0.0.1:0").unwrap()
}
fn deadline() -> RequestScope {
    RequestScope::new(Duration::from_secs(2), "native-boundary".into())
}

#[test]
fn pinned_address_survives_unresolvable_dns_and_schema_is_typed() {
    let server = bind();
    let port = server.local_addr().unwrap().port();
    let worker = thread::spawn(move || {
        let (mut stream, _) = server.accept().unwrap();
        let headers = read_headers(&mut stream);
        assert!(headers.starts_with("GET /effect HTTP/1.1"));
        assert!(headers.contains("host: unresolvable.invalid"));
        stream
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 11\r\n\r\n{\"count\":3}")
            .unwrap();
    });
    let client = client(port, 1, 1);
    let mut req = request(Method::GET);
    req.body = Bytes::new();
    assert_eq!(
        typed_value::json(&RESPONSE, &client.send(&deadline(), &req, 1).unwrap().fields).unwrap(),
        serde_json::json!({"count": 3})
    );
    worker.join().unwrap();
}

#[test]
fn read_only_retry_keeps_correlation_and_one_absolute_deadline() {
    let server = bind();
    let port = server.local_addr().unwrap().port();
    let worker = thread::spawn(move || {
        let (mut first, _) = server.accept().unwrap();
        let first_headers = read_headers(&mut first).to_ascii_lowercase();
        let first_id = first_headers
            .lines()
            .find(|line| line.starts_with("x-request-id:"))
            .unwrap()
            .to_owned();
        let first_trace = first_headers
            .lines()
            .find(|line| line.starts_with("traceparent:"))
            .unwrap()
            .to_owned();
        drop(first);
        let (mut second, _) = server.accept().unwrap();
        let second_headers = read_headers(&mut second).to_ascii_lowercase();
        let second_id = second_headers
            .lines()
            .find(|line| line.starts_with("x-request-id:"))
            .unwrap()
            .to_owned();
        assert_eq!(first_id, second_id);
        let second_trace = second_headers
            .lines()
            .find(|line| line.starts_with("traceparent:"))
            .unwrap()
            .to_owned();
        assert_eq!(first_trace, second_trace, "retry changed the trace context");
        assert!(first_trace.contains(TRACE));
        second
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 11\r\n\r\n{\"count\":3}")
            .unwrap();
    });
    let client = client(port, 1, 1);
    let scope = deadline();
    let original_deadline = scope.deadline();
    let mut req = request(Method::GET);
    req.body = Bytes::new();
    req.traceparent = Some(TRACE);
    assert_eq!(
        typed_value::json(&RESPONSE, &client.send(&scope, &req, 2).unwrap().fields).unwrap(),
        serde_json::json!({"count": 3})
    );
    assert_eq!(scope.deadline(), original_deadline);
    worker.join().unwrap();
}

#[test]
fn forbidden_redirect_is_not_followed() {
    let server = bind();
    let port = server.local_addr().unwrap().port();
    let worker = thread::spawn(move || {
        let (mut stream, _) = server.accept().unwrap();
        read_headers(&mut stream);
        stream
            .write_all(b"HTTP/1.1 302 Found\r\nLocation: http://127.0.0.2/private\r\nContent-Length: 0\r\n\r\n")
            .unwrap();
    });
    let client = client(port, 1, 1);
    let mut req = request(Method::GET);
    req.body = Bytes::new();
    assert_eq!(
        client.send(&deadline(), &req, 2).unwrap_err(),
        TransportOutcome::DeniedRedirect
    );
    worker.join().unwrap();
}

#[test]
fn nonloopback_plaintext_denied_and_tls_does_not_downgrade() {
    let denied = OutboundClient::new(Destination {
        host: "private.test",
        port: 443,
        tls: false,
        approved_addresses: vec!["192.0.2.1".parse().unwrap()],
        max_response_bytes: 256,
        max_in_flight: 1,
        max_waiters: 1,
        breaker_threshold: 3,
        breaker_cooldown: Duration::from_secs(1),
    });
    assert!(matches!(denied, Err(TransportOutcome::DeniedDestination)));
    let server = bind();
    let port = server.local_addr().unwrap().port();
    let worker = thread::spawn(move || {
        let (mut stream, _) = server.accept().unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let mut bytes = [0u8; 64];
        let n = stream.read(&mut bytes).unwrap();
        assert_ne!(&bytes[..n.min(4)], b"GET ");
        let _ = stream
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 11\r\n\r\n{\"count\":3}");
    });
    let dest = Destination {
        host: "private.test",
        port,
        tls: true,
        approved_addresses: vec!["127.0.0.1".parse().unwrap()],
        max_response_bytes: 256,
        max_in_flight: 1,
        max_waiters: 1,
        breaker_threshold: 3,
        breaker_cooldown: Duration::from_secs(1),
    };
    let client = OutboundClient::new(dest).unwrap();
    let mut req = request(Method::GET);
    req.body = Bytes::new();
    assert_eq!(
        client.send(&deadline(), &req, 1).unwrap_err(),
        TransportOutcome::OutcomeUnknown
    );
    worker.join().unwrap();
}

#[test]
fn dependency_circuit_opens_after_bounded_consecutive_transport_failures() {
    let server = bind();
    let port = server.local_addr().unwrap().port();
    let worker = thread::spawn(move || {
        for _ in 0..3 {
            let (mut stream, _) = server.accept().unwrap();
            read_headers(&mut stream);
            drop(stream);
        }
    });
    let client = client(port, 1, 1);
    let mut req = request(Method::GET);
    req.body = Bytes::new();
    for _ in 0..3 {
        assert_eq!(
            client.send(&deadline(), &req, 1).unwrap_err(),
            TransportOutcome::OutcomeUnknown
        );
    }
    assert_eq!(
        client.send(&deadline(), &req, 1).unwrap_err(),
        TransportOutcome::CircuitOpen
    );
    worker.join().unwrap();
}

#[test]
fn slow_service_and_partial_body_are_not_successful_responses() {
    let slow = bind();
    let port = slow.local_addr().unwrap().port();
    let worker = thread::spawn(move || {
        let (mut stream, _) = slow.accept().unwrap();
        read_headers(&mut stream);
        thread::sleep(Duration::from_millis(180));
        let _ = stream
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 11\r\n\r\n{\"count\":3}");
    });
    let slow_client = client(port, 1, 1);
    let mut req = request(Method::GET);
    req.body = Bytes::new();
    let scope = RequestScope::new(Duration::from_millis(35), "slow".into());
    assert_eq!(
        slow_client.send(&scope, &req, 1).unwrap_err(),
        TransportOutcome::DeadlineExceeded
    );
    worker.join().unwrap();

    let partial = bind();
    let port = partial.local_addr().unwrap().port();
    let worker = thread::spawn(move || {
        let (mut stream, _) = partial.accept().unwrap();
        read_headers(&mut stream);
        stream
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 30\r\n\r\n{\"count\":")
            .unwrap();
    });
    let client = client(port, 1, 1);
    assert_eq!(
        client.send(&deadline(), &req, 1).unwrap_err(),
        TransportOutcome::OutcomeUnknown
    );
    worker.join().unwrap();
}

#[test]
fn disconnect_after_remote_effect_does_not_replay_post() {
    let server = bind();
    let port = server.local_addr().unwrap().port();
    let effects = Arc::new(AtomicUsize::new(0));
    let observed = Arc::clone(&effects);
    let worker = thread::spawn(move || {
        let (mut stream, _) = server.accept().unwrap();
        let headers = read_headers(&mut stream);
        assert!(headers.starts_with("POST /effect HTTP/1.1"));
        let mut body = [0; 11];
        stream.read_exact(&mut body).unwrap();
        assert_eq!(&body, br#"{"count":1}"#);
        observed.fetch_add(1, Ordering::SeqCst);
        // Simulates effect persisted at the peer, followed by disconnect before acknowledgement.
    });
    let client = client(port, 1, 1);
    assert_eq!(
        client.send(&deadline(), &request(Method::POST), 5).unwrap_err(),
        TransportOutcome::OutcomeUnknown
    );
    worker.join().unwrap();
    assert_eq!(effects.load(Ordering::SeqCst), 1);
}

#[test]
fn per_dependency_waiting_is_bounded_and_cancelled_waiter_releases_slot() {
    let server = bind();
    let port = server.local_addr().unwrap().port();
    let (accepted, is_accepted) = mpsc::channel();
    let (release, released) = mpsc::channel();
    let worker = thread::spawn(move || {
        let (mut stream, _) = server.accept().unwrap();
        read_headers(&mut stream);
        accepted.send(()).unwrap();
        released.recv_timeout(Duration::from_secs(2)).unwrap();
        stream
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 11\r\n\r\n{\"count\":3}")
            .unwrap();
    });
    let client = client(port, 1, 1);
    let first = deadline();
    let waiting = deadline();
    let mut req = request(Method::GET);
    req.body = Bytes::new();
    thread::scope(|threads| {
        let first_send = threads.spawn(|| client.send(&first, &req, 1));
        is_accepted.recv_timeout(Duration::from_secs(2)).unwrap();
        let second_send = threads.spawn(|| client.send(&waiting, &req, 1));
        let start = Instant::now();
        while client.state.lock().unwrap().waiters != 1 {
            assert!(start.elapsed() < Duration::from_secs(1));
            thread::sleep(Duration::from_millis(2));
        }
        assert_eq!(
            client.send(&deadline(), &req, 1).unwrap_err(),
            TransportOutcome::QueueFull
        );
        waiting.cancel();
        assert_eq!(second_send.join().unwrap().unwrap_err(), TransportOutcome::Cancelled);
        release.send(()).unwrap();
        assert_eq!(
            typed_value::json(&RESPONSE, &first_send.join().unwrap().unwrap().fields).unwrap(),
            serde_json::json!({"count": 3})
        );
    });
    worker.join().unwrap();
    assert_eq!(client.state.lock().unwrap().waiters, 0);
}
