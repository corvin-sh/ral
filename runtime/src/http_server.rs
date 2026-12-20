use crate::client_route::ClientRoutes;
use crate::scope::{RequestScope, ScopeError};
use crate::{
    auth, crypto, evolution, observability, open_database, protocol, response_stream, runtime_application, secrets,
    security, storage, stream, transaction, transaction_once, Application, Failure, Principal, Schema, WireFormat,
};
use base64::Engine;
use http_body_util::{BodyExt, Full};
use hyper::body::{Bytes, Incoming};
use hyper::service::service_fn;
use hyper::{Request, Response};
use hyper_util::rt::TokioIo;
use std::convert::Infallible;
use std::io;
use std::io::Write;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::net::TcpStream;

const QUEUED_CONNECTIONS: usize = 16;
const HEADER_LIMIT: usize = 16 * 1024;
static REQUEST_SEQUENCE: AtomicU64 = AtomicU64::new(0);

type WireResponse = Response<http_body_util::combinators::UnsyncBoxBody<Bytes, io::Error>>;
type IncomingRequest = Request<Incoming>;

fn timeout() -> Result<Duration, String> {
    match std::env::var("RAL_REQUEST_TIMEOUT_MS") {
        Ok(raw) => {
            let ms = raw.parse::<u64>().map_err(|_| "invalid RAL_REQUEST_TIMEOUT_MS")?;
            if !(1..=30_000).contains(&ms) {
                return Err("RAL_REQUEST_TIMEOUT_MS must be 1..=30000".into());
            }
            Ok(Duration::from_millis(ms))
        }
        Err(std::env::VarError::NotPresent) => Ok(Duration::from_secs(5)),
        Err(_) => Err("RAL_REQUEST_TIMEOUT_MS must be UTF-8".into()),
    }
}

fn context(timeout: Duration) -> RequestScope {
    let epoch = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let sequence = REQUEST_SEQUENCE.fetch_add(1, Ordering::Relaxed);
    RequestScope::new(timeout, format!("{epoch:x}-{sequence:x}"))
}

fn scope_failure(error: ScopeError) -> Failure {
    match error {
        ScopeError::Cancelled => Failure::new(499, "request_cancelled", "request cancelled"),
        ScopeError::DeadlineExceeded => Failure::new(504, "deadline_exceeded", "request deadline exceeded"),
    }
}

fn response(
    result: Result<protocol::WireResponse, Failure>,
    scope: &RequestScope,
    trace: Option<&observability::TraceContext>,
) -> WireResponse {
    let wire = match result {
        Ok(wire) => wire,
        Err(error) => {
            if error.status >= 500 {
                eprintln!("request failed: {}", error.code);
            }
            protocol::WireResponse {
                status: error.status,
                value: error.json(),
                format: WireFormat::Json,
                stream: false,
            }
        }
    };
    let mut status = wire.status;
    let mut kind = "application/json";
    let body = if wire.stream {
        match scope.transfer_to_response() {
            Ok(response_scope) => {
                let producer_scope = response_scope.child(Duration::from_secs(30));
                let (sender, receiver) = tokio::sync::mpsc::channel(2);
                tokio::task::spawn_blocking(move || {
                    let reader = protocol::JsonStream::new(wire.value);
                    let mut chunks = match stream::OwnedChunks::new(reader, 16 * 1024) {
                        Ok(chunks) => chunks,
                        Err(_) => return,
                    };
                    while let Ok(Some(chunk)) = chunks.next_chunk(|| {
                        producer_scope
                            .check()
                            .map_err(|_| io::Error::new(io::ErrorKind::Interrupted, "response cancelled"))
                    }) {
                        if sender.blocking_send(chunk).is_err() {
                            break;
                        }
                    }
                });
                let mut builder = Response::builder()
                    .status(status)
                    .header("Content-Type", kind)
                    .header("X-Request-Id", scope.correlation());
                if let Some(trace) = trace {
                    builder = builder.header("traceparent", trace.traceparent());
                }
                return builder
                    .body(response_stream::owned_frames(receiver, response_scope).boxed_unsync())
                    .expect("validated response metadata");
            }
            Err(_) => {
                status = 504;
                Bytes::from_static(br#"{"error":{"code":"deadline_exceeded"}}"#)
            }
        }
    } else {
        let encoded: Result<Vec<u8>, String> = match wire.format {
            WireFormat::Cbor => {
                kind = "application/cbor";
                serde_cbor::to_vec(&wire.value).map_err(|error| error.to_string())
            }
            WireFormat::Base64Cbor => {
                kind = "application/base64+cbor";
                serde_cbor::to_vec(&wire.value)
                    .map(|encoded| base64::engine::general_purpose::STANDARD.encode(encoded).into_bytes())
                    .map_err(|error| error.to_string())
            }
            _ => protocol::canonical_json(&wire.value).map_err(|error| error.to_string()),
        };
        match encoded {
            Ok(bytes) => Bytes::from(bytes),
            Err(_) => {
                eprintln!("response encoding failed after commit");
                status = 500;
                kind = "application/json";
                Bytes::from_static(
                    br#"{"error":{"code":"outcome_unknown","message":"response encoding failed after commit"}}"#,
                )
            }
        }
    };
    let mut builder = Response::builder()
        .status(status)
        .header("Content-Type", kind)
        .header("X-Request-Id", scope.correlation());
    if let Some(trace) = trace {
        builder = builder.header("traceparent", trace.traceparent());
    }
    builder
        .body(Full::new(body).map_err(|never| match never {}).boxed_unsync())
        .expect("validated response metadata")
}

async fn body(
    mut incoming: Incoming,
    scope: &RequestScope,
    expected: Option<usize>,
    limit: usize,
) -> Result<Vec<u8>, Failure> {
    if expected.is_some_and(|n| n > limit) {
        return Err(Failure::new(413, "body_too_large", "request body exceeds route limit"));
    }
    let mut bytes = Vec::with_capacity(expected.unwrap_or(0).min(limit));
    loop {
        scope.check().map_err(scope_failure)?;
        let frame = tokio::time::timeout_at(scope.deadline().into(), incoming.frame())
            .await
            .map_err(|_| scope_failure(ScopeError::DeadlineExceeded))?;
        let Some(frame) = frame else { break };
        let frame = frame.map_err(|_| Failure::new(400, "invalid_input", "incomplete HTTP request body"))?;
        if let Ok(data) = frame.into_data() {
            if data.len() > limit - bytes.len() {
                return Err(Failure::new(413, "body_too_large", "request body exceeds route limit"));
            }
            bytes.extend_from_slice(&data);
        } else {
            // Request trailers cannot modify a typed, complete request.
            return Err(Failure::new(400, "invalid_input", "unexpected request trailers"));
        }
    }
    scope.check().map_err(scope_failure)?;
    if expected.is_some_and(|length| bytes.len() != length) {
        return Err(Failure::new(
            400,
            "invalid_input",
            "request body length differs from Content-Length",
        ));
    }
    Ok(bytes)
}

async fn route(
    request: IncomingRequest,
    scope: Arc<RequestScope>,
    connection: Arc<Mutex<Option<rusqlite::Connection>>>,
    schema: Arc<Schema>,
    path: Arc<PathBuf>,
    credentials: Option<Arc<auth::Auth>>,
    clients: Arc<ClientRoutes>,
    secret: Option<Arc<secrets::SecretStore>>,
) -> Result<WireResponse, Infallible> {
    let trace = observability::inbound_trace_values(
        request
            .headers()
            .get_all("traceparent")
            .iter()
            .map(|value| value.to_str().ok()),
    )
    .and_then(|parent| parent.child().ok())
    .or_else(|| observability::TraceContext::fresh().ok());
    let table_name = request
        .uri()
        .path()
        .strip_prefix('/')
        .and_then(|route| route.split('/').next());
    let name = schema
        .application
        .tables
        .iter()
        .find(|table| Some(table.name) == table_name)
        .map_or("unknown", |table| table.name);
    let mut span = observability::Span::start(name, trace.clone());
    let result = async {
        scope.check().map_err(scope_failure)?;
        // Hyper is the sole parser. Every header occurrence is retained.
        let headers = request
            .headers()
            .iter()
            .map(|(name, value)| {
                tiny_http::Header::from_bytes(name.as_str().as_bytes(), value.as_bytes()).map_err(|_| {
                    if name.as_str() == "authorization" {
                        Failure::new(401, "unauthorized", "valid bearer credential required")
                    } else {
                        Failure::new(400, "invalid_input", "invalid HTTP header")
                    }
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let principal = match credentials.as_ref() {
            Some(credentials) => credentials.http(&headers)?,
            None => Principal::Anonymous,
        };
        let method = tiny_http::Method::from_str(request.method().as_str())
            .map_err(|_| Failure::new(405, "method_not_allowed", "unsupported HTTP method"))?;
        if request.uri().scheme().is_some() || request.uri().authority().is_some() {
            return Err(Failure::new(400, "invalid_input", "absolute request target forbidden"));
        }
        let url = request
            .uri()
            .path_and_query()
            .map(|value| value.as_str().to_owned())
            .filter(|path| path.starts_with('/') && !path.starts_with("//"))
            .ok_or_else(|| Failure::new(400, "invalid_input", "invalid request target"))?;
        let mut generation = None;
        for header in &headers {
            if header.field.equiv("X-RAL-Generation") && generation.replace(header.value.as_str()).is_some() {
                return Err(Failure::new(
                    400,
                    "invalid_input",
                    "duplicate history generation header",
                ));
            }
        }
        let expected = request
            .headers()
            .get_all(hyper::header::CONTENT_LENGTH)
            .iter()
            .map(|header| {
                header
                    .to_str()
                    .ok()
                    .and_then(|text| text.parse::<usize>().ok())
                    .ok_or_else(|| Failure::new(400, "invalid_input", "invalid Content-Length"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let transfers = request
            .headers()
            .get_all(hyper::header::TRANSFER_ENCODING)
            .iter()
            .count();
        if expected.len() > 1 || transfers > 1 || !expected.is_empty() && transfers > 0 {
            return Err(Failure::new(400, "invalid_input", "ambiguous HTTP message framing"));
        }
        let crypto_entry = url
            .strip_prefix("/@crypto/")
            .and_then(|name| schema.application.crypto.iter().find(|entry| entry.name == name));
        let limit = if let Some(entry) = crypto_entry {
            if method != tiny_http::Method::Post {
                return Err(Failure::new(405, "method_not_allowed", "crypto requires POST"));
            }
            let content_types = request.headers().get_all(hyper::header::CONTENT_TYPE);
            if content_types.iter().count() != 1
                || content_types.iter().next().and_then(|value| value.to_str().ok()) != Some("application/json")
            {
                return Err(Failure::new(
                    415,
                    "unsupported_media_type",
                    "crypto requires application/json",
                ));
            }
            crypto::http_limit(entry)
        } else if url.starts_with("/@crypto/") {
            return Err(Failure::new(
                404,
                "not_found",
                "crypto operation not declared in RAL source",
            ));
        } else {
            protocol::request_limit(&url, &method, schema.application.routes)
        };
        let payload = body(request.into_body(), &scope, expected.first().copied(), limit).await?;
        scope.check().map_err(scope_failure)?;
        let result = if method == tiny_http::Method::Get && url == "/_ready" {
            let clients = Arc::clone(&clients);
            let probe_scope = Arc::clone(&scope);
            let connection = Arc::clone(&connection);
            let schema = Arc::clone(&schema);
            let path = Arc::clone(&path);
            tokio::task::spawn_blocking(move || {
                {
                    let mut db = connection
                        .lock()
                        .map_err(|_| Failure::new(503, "not_ready", "database readiness unavailable"))?;
                    transaction(&mut db, &schema, false, |db| {
                        runtime_application::authorize_readiness(db, &schema, principal)
                    })?;
                }
                probe_scope.check().map_err(scope_failure)?;
                clients.readiness(&probe_scope)?;
                probe_scope.check().map_err(scope_failure)?;
                let mut db = connection
                    .lock()
                    .map_err(|_| Failure::new(503, "not_ready", "database readiness unavailable"))?;
                let ready = runtime_application::readiness(&mut db, &schema, &path, principal, Some(&probe_scope))?;
                probe_scope.check().map_err(scope_failure)?;
                Ok(ready)
            })
            .await
            .map_err(|_| Failure::new(503, "not_ready", "readiness worker terminated"))?
        } else if let Some(entry) = crypto_entry {
            let generation = generation.map(str::to_owned);
            let crypto_scope = Arc::clone(&scope);
            let connection = Arc::clone(&connection);
            let schema = Arc::clone(&schema);
            let secret = secret.clone();
            tokio::task::spawn_blocking(move || {
                crypto_scope.check().map_err(scope_failure)?;
                let mut db = connection
                    .lock()
                    .map_err(|_| Failure::internal("worker connection poisoned"))?;
                crypto::http(
                    entry,
                    &schema,
                    &mut db,
                    principal,
                    generation.as_deref(),
                    secret.as_deref(),
                    &payload,
                    &crypto_scope,
                )
            })
            .await
            .map_err(|_| Failure::new(500, "outcome_unknown", "crypto worker terminated without a result"))?
        } else if url.starts_with("/@client/") {
            let traceparent = trace.as_ref().map(observability::TraceContext::traceparent);
            let generation = generation.map(str::to_owned);
            let method = method.as_str().to_owned();
            let client_scope = Arc::clone(&scope);
            let clients = Arc::clone(&clients);
            let connection = Arc::clone(&connection);
            let schema = Arc::clone(&schema);
            tokio::task::spawn_blocking(move || {
                let method = tiny_http::Method::from_str(&method)
                    .map_err(|_| Failure::new(405, "method_not_allowed", "unsupported HTTP method"))?;
                clients.dispatch(&client_scope, &method, &url, &payload, traceparent.as_deref(), |spec| {
                    let mut db = connection
                        .lock()
                        .map_err(|_| Failure::internal("worker connection poisoned"))?;
                    transaction(&mut db, &schema, false, |db| {
                        let action = if spec.method == "GET" { "read" } else { "write" };
                        security::authorize_named_resource(
                            db,
                            principal,
                            &format!("client/{}", spec.name),
                            action,
                            spec.allowed_roles,
                        )?;
                        evolution::require_generation(db, generation.as_deref())?;
                        Ok(())
                    })
                })
            })
            .await
            .map_err(|_| Failure::new(500, "outcome_unknown", "outbound worker terminated without a result"))?
        } else {
            let mut db = connection
                .lock()
                .map_err(|_| Failure::internal("worker connection poisoned"))?;
            let signing = secret.as_ref().and_then(|store| store.lookup("storage_link_key"));
            return protocol::dispatch(
                &mut db,
                &schema,
                schema.application.tables,
                schema.application.routes,
                &method,
                &url,
                payload,
                &headers,
                principal,
                generation,
                trace.clone(),
                &path,
                signing,
            );
        }?;
        Ok(protocol::WireResponse {
            status: result.0,
            value: result.1,
            format: WireFormat::Json,
            stream: false,
        })
    }
    .await;
    span.finish(result.as_ref().map_or_else(|error| error.status, |wire| wire.status));
    Ok(response(result, &scope, trace.as_ref()))
}

async fn worker(
    receiver: Arc<tokio::sync::Mutex<tokio::sync::mpsc::Receiver<(TcpStream, RequestScope)>>>,
    stopped: Arc<AtomicBool>,
    path: Arc<PathBuf>,
    schema: Arc<Schema>,
    credentials: Option<Arc<auth::Auth>>,
    clients: Arc<ClientRoutes>,
    secret: Option<Arc<secrets::SecretStore>>,
) -> Result<(), String> {
    let db = open_database(&path, false).map_err(|error| error.to_string())?;
    let connection = Arc::new(Mutex::new(Some(db)));
    loop {
        let received = receiver.lock().await.recv().await;
        let Some((socket, request_scope)) = received else { break };
        let scope = Arc::new(request_scope);
        let service_scope = Arc::clone(&scope);
        let connection = Arc::clone(&connection);
        let schema = Arc::clone(&schema);
        let credentials = credentials.clone();
        let clients = Arc::clone(&clients);
        let path = Arc::clone(&path);
        let secret = secret.clone();
        let service = service_fn(move |request| {
            route(
                request,
                Arc::clone(&service_scope),
                Arc::clone(&connection),
                Arc::clone(&schema),
                Arc::clone(&path),
                credentials.clone(),
                Arc::clone(&clients),
                secret.clone(),
            )
        });
        let mut builder = hyper::server::conn::http1::Builder::new();
        builder.keep_alive(false).max_buf_size(HEADER_LIMIT);
        let connection = builder.serve_connection(TokioIo::new(socket), service);
        match tokio::time::timeout_at(scope.deadline().into(), connection).await {
            Ok(Ok(())) => {}
            Ok(Err(_)) => {
                eprintln!("HTTP transport closed before full response delivery; committed writes are not replayed")
            }
            Err(_) => eprintln!("HTTP request deadline elapsed during transport; committed writes are not replayed"),
        }
        // The transport may have closed before a complete request/response; cancel
        // this request's scope even when no route callback has executed.
        scope.cancel();
        if stopped.load(Ordering::Acquire) {
            break;
        }
    }
    Ok(())
}

async fn accept(
    listener: tokio::net::TcpListener,
    timeout: Duration,
    stopped: Arc<AtomicBool>,
    path: Arc<PathBuf>,
    schema: Arc<Schema>,
    credentials: Option<Arc<auth::Auth>>,
    clients: Arc<ClientRoutes>,
    worker_count: usize,
    secret: Option<Arc<secrets::SecretStore>>,
) -> Result<(), String> {
    let (sender, receiver) = tokio::sync::mpsc::channel(QUEUED_CONNECTIONS);
    let receiver = Arc::new(tokio::sync::Mutex::new(receiver));
    let mut workers = tokio::task::JoinSet::new();
    for _ in 0..worker_count {
        workers.spawn(worker(
            Arc::clone(&receiver),
            Arc::clone(&stopped),
            Arc::clone(&path),
            Arc::clone(&schema),
            credentials.clone(),
            Arc::clone(&clients),
            secret.clone(),
        ));
    }
    let mut failure = None;
    while !stopped.load(Ordering::Acquire) {
        if let Some(result) = workers.try_join_next() {
            failure = Some(match result {
                Ok(Err(error)) => error,
                Ok(Ok(())) => "HTTP worker exited unexpectedly".into(),
                Err(_) => "HTTP worker panicked; requests were not replayed".into(),
            });
            stopped.store(true, Ordering::Release);
            break;
        }
        let accepted = tokio::time::timeout(Duration::from_millis(250), listener.accept()).await;
        match accepted {
            Ok(Ok((socket, _))) => {
                let request_scope = context(timeout);
                match sender.try_send((socket, request_scope)) {
                    Ok(()) => {}
                    Err(tokio::sync::mpsc::error::TrySendError::Full(_)) => {
                        // No additional application task or body buffer is created;
                        // close immediately. OS listen backlog remains outside this bound.
                    }
                    Err(tokio::sync::mpsc::error::TrySendError::Closed(_)) => break,
                }
            }
            Ok(Err(error)) => {
                failure = Some(format!("HTTP accept failed: {error}"));
                break;
            }
            Err(_) => {}
        }
    }
    drop(sender);
    while let Some(task) = workers.join_next().await {
        match task {
            Ok(Ok(())) => {}
            Ok(Err(error)) => {
                failure.get_or_insert(error);
            }
            Err(_) => {
                failure.get_or_insert("HTTP worker panicked; requests were not replayed".into());
            }
        }
    }
    Err(failure.unwrap_or_else(|| "HTTP server stopped".into()))
}

pub(super) fn serve(
    path: &Path,
    address: &str,
    application: &'static Application,
    schema: Arc<Schema>,
) -> Result<(), String> {
    let address: SocketAddr = address
        .parse()
        .map_err(|error| format!("invalid bind address: {error}"))?;
    if !address.ip().is_loopback() {
        return Err(
            "only loopback addresses are permitted; external TLS termination is required on untrusted networks".into(),
        );
    }
    let timeout = timeout()?;
    let clients = Arc::new(ClientRoutes::new(application.clients)?);
    let credentials = if schema.security_required {
        Some(Arc::new(auth::Auth::load()?))
    } else {
        None
    };
    let secret = secrets::SecretStore::load_from_env()?.map(Arc::new);
    let mut connection = Some(open_database(path, false).map_err(|error| error.to_string())?);
    transaction(&mut connection, &schema, false, |_| Ok(())).map_err(|error| error.to_string())?;
    if !application.stores.is_empty() {
        transaction_once(&mut connection, &schema, true, |db| {
            storage::reconcile_pending(db, path, application.stores)?;
            storage::cleanup_deleted(db, path, application.stores)?;
            storage::cleanup_orphans(db, path, application.stores)?;
            Ok(())
        })
        .map_err(|error| error.to_string())?;
    }
    let worker_count = match std::env::var("RAL_HTTP_WORKERS") {
        Ok(value) => value
            .parse::<usize>()
            .ok()
            .filter(|n| (1..=16).contains(n))
            .ok_or_else(|| "RAL_HTTP_WORKERS must be 1..=16".to_owned())?,
        Err(std::env::VarError::NotPresent) => std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(2)
            .clamp(2, 16),
        Err(_) => return Err("RAL_HTTP_WORKERS must be UTF-8".into()),
    };
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(worker_count + 1)
        .enable_all()
        .build()
        .map_err(|error| format!("cannot start bounded HTTP executor: {error}"))?;
    let listener = runtime
        .block_on(tokio::net::TcpListener::bind(address))
        .map_err(|error| format!("cannot bind HTTP server: {error}"))?;
    println!("{}", listener.local_addr().map_err(|error| error.to_string())?);
    std::io::stdout()
        .flush()
        .map_err(|error| format!("cannot publish listening address: {error}"))?;
    runtime.block_on(accept(
        listener,
        timeout,
        Arc::new(AtomicBool::new(false)),
        Arc::new(path.to_owned()),
        schema,
        credentials,
        clients,
        worker_count,
        secret,
    ))
}
