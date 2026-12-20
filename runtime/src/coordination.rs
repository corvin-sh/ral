//! etcd v3.5+ JSON gRPC gateway adapter. All reads used for authority are linearizable.
//! The process talks only to a loopback gateway; an authenticated TLS sidecar and
//! a quorum-backed etcd cluster are operator prerequisites, not provided here.
use base64::{engine::general_purpose::STANDARD, Engine};
use rusqlite::OptionalExtension;
use serde_json::{json, Value};
use std::io::{BufRead, BufReader};
use std::net::SocketAddr;
use std::time::Duration;

#[derive(Debug)]
pub enum Error {
    Invalid(&'static str),
    Unavailable,
    Lost,
    Gap,
    ClusterChanged,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}",
            match self {
                Self::Invalid(message) => message,
                Self::Unavailable => "coordinator outcome unknown or unavailable",
                Self::Lost => "lease ownership lost or precondition failed",
                Self::Gap => "watch history compacted or observation incomplete; resnapshot required",
                Self::ClusterChanged => "coordinator cluster identity changed; operation rejected",
            }
        )
    }
}

pub type Result<T, E = Error> = std::result::Result<T, E>;

fn number(value: &Value, field: &str) -> Result<i64> {
    value
        .get(field)
        .and_then(|value| value.as_str())
        .and_then(|value| value.parse().ok())
        .ok_or(Error::Unavailable)
}

fn transaction_succeeded(value: &Value) -> Result<bool> {
    // ProtoJSON omits a proto3 Boolean's default false value.
    match value.get("succeeded") {
        None => Ok(false),
        Some(Value::Bool(value)) => Ok(*value),
        Some(_) => Err(Error::Unavailable),
    }
}

fn b64(value: &str) -> String {
    STANDARD.encode(value)
}

fn header(value: &Value, expected: u64) -> Result<i64> {
    let head = value.get("header").ok_or(Error::Unavailable)?;
    if head
        .get("cluster_id")
        .and_then(Value::as_str)
        .and_then(|id| id.parse::<u64>().ok())
        != Some(expected)
    {
        return Err(Error::ClusterChanged);
    }
    number(head, "revision")
}

/// Compiler-emitted policy; never selected by a coordinator request.
#[derive(Clone, Copy)]
pub struct Descriptor {
    pub name: &'static str,
    pub allowed_roles: &'static [i64],
}

#[derive(Clone, Debug)]
pub struct Lease {
    pub id: i64,
    pub revision: i64,
    pub cluster: u64,
    pub key: String,
}

pub struct Coordinator {
    base: String,
    cluster: u64,
    prefix: String,
    agent: ureq::Agent,
}

impl Coordinator {
    pub fn from_env(name: &str, subject: i64, tenant: i64, generation: Option<&str>) -> Result<Self> {
        if subject < 0
            || tenant < 0
            || name.is_empty()
            || !name.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        {
            return Err(Error::Invalid("invalid coordinator identity"));
        }
        let permitted = std::env::var("RAL_COORD_AUTH_SUBJECT")
            .map_err(|_| Error::Invalid("RAL_COORD_AUTH_SUBJECT operator policy required"))?
            .parse::<i64>()
            .map_err(|_| Error::Invalid("invalid coordinator authorization policy"))?;
        if permitted != subject {
            return Err(Error::Lost);
        }
        let address = std::env::var("RAL_ETCD_ENDPOINT").map_err(|_| Error::Invalid("RAL_ETCD_ENDPOINT required"))?;
        let address = address.strip_prefix("http://").ok_or(Error::Invalid(
            "etcd gateway must be reached through loopback HTTP to operator TLS sidecar",
        ))?;
        let socket: SocketAddr = address
            .parse()
            .map_err(|_| Error::Invalid("etcd gateway must be a loopback IP:port"))?;
        if !socket.ip().is_loopback() {
            return Err(Error::Invalid("etcd gateway must be loopback"));
        }
        let cluster = std::env::var("RAL_ETCD_CLUSTER_ID")
            .map_err(|_| Error::Invalid("RAL_ETCD_CLUSTER_ID required"))?
            .parse::<u64>()
            .map_err(|_| Error::Invalid("invalid RAL_ETCD_CLUSTER_ID"))?;
        let namespace =
            std::env::var("RAL_ETCD_NAMESPACE").map_err(|_| Error::Invalid("RAL_ETCD_NAMESPACE required"))?;
        if namespace.is_empty()
            || namespace.len() > 64
            || !namespace
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        {
            return Err(Error::Invalid("invalid RAL_ETCD_NAMESPACE"));
        }
        let epoch = std::env::var("RAL_COORD_EPOCH").map_err(|_| Error::Invalid("RAL_COORD_EPOCH required"))?;
        if epoch.is_empty()
            || epoch.len() > 128
            || !epoch.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        {
            return Err(Error::Invalid("invalid RAL_COORD_EPOCH"));
        }
        if generation.is_some_and(|value| {
            value.len() < 16
                || value.len() > 128
                || !value
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-')
        }) {
            return Err(Error::Invalid("invalid history generation"));
        }
        let agent = ureq::AgentBuilder::new()
            .timeout_connect(Duration::from_secs(2))
            .timeout_read(Duration::from_secs(3))
            .timeout_write(Duration::from_secs(2))
            .redirects(0)
            .build();
        Ok(Self {
            base: format!("http://{socket}"),
            cluster,
            prefix: format!(
                "/ral/{namespace}/{name}/{epoch}/{}/{tenant}/{subject}/",
                generation.unwrap_or("legacy")
            ),
            agent,
        })
    }

    fn post(&self, endpoint: &str, request: Value) -> Result<Value> {
        let response = self
            .agent
            .post(&format!("{}{endpoint}", self.base))
            .send_json(request)
            .map_err(|_| Error::Unavailable)?;
        let value: Value = response.into_json().map_err(|_| Error::Unavailable)?;
        header(&value, self.cluster)?;
        Ok(value)
    }

    fn key(&self, suffix: &str) -> String {
        format!("{}{}", self.prefix, suffix)
    }

    fn get(&self, key: &str) -> Result<Option<Value>> {
        let result = self.post("/v3/kv/range", json!({"key":b64(key)}))?;
        Ok(result
            .get("kvs")
            .and_then(Value::as_array)
            .and_then(|keys| keys.first())
            .cloned())
    }

    fn grant(&self, seconds: i64) -> Result<i64> {
        if !(5..=3600).contains(&seconds) {
            return Err(Error::Invalid("TTL must be between 5 and 3600 seconds"));
        }
        let response = self.post("/v3/lease/grant", json!({"TTL":seconds.to_string()}))?;
        let id = number(&response, "ID")?;
        if id == 0 {
            return Err(Error::Unavailable);
        }
        Ok(id)
    }

    fn revoke(&self, id: i64) -> Result<()> {
        self.post("/v3/lease/revoke", json!({"ID":id.to_string()}))?;
        Ok(())
    }

    fn acquire_key(&self, key: String, ttl: i64) -> Result<Option<Lease>> {
        let id = self.grant(ttl)?;
        let response = self.post(
            "/v3/kv/txn",
            json!({
                "compare":[{"key":b64(&key),"target":"VERSION","result":"EQUAL","version":"0"}],
                "success":[{"request_put":{"key":b64(&key),"value":b64("held"),"lease":id.to_string()}}]
            }),
        );
        match response {
            Ok(value) if transaction_succeeded(&value)? => {
                let revision = header(&value, self.cluster)?;
                Ok(Some(Lease {
                    id,
                    revision,
                    cluster: self.cluster,
                    key,
                }))
            }
            Ok(_) => {
                // A failed cleanup never grants ownership.
                let _ = self.revoke(id);
                Ok(None)
            }
            _ => Err(Error::Unavailable), // unknown outcome; lease expires without keepalive
        }
    }

    /// CAS for an exclusive holder; the creation revision is the fencing token.
    pub fn acquire(&self, ttl: i64) -> Result<Option<Lease>> {
        self.acquire_key(self.key("leader"), ttl)
    }

    fn owner(&self, lease: &Lease) -> Result<()> {
        if lease.cluster != self.cluster || !lease.key.starts_with(&self.prefix) || lease.id == 0 || lease.revision <= 0
        {
            return Err(Error::Lost);
        }
        let stored = self.get(&lease.key)?.ok_or(Error::Lost)?;
        if number(&stored, "create_revision")? != lease.revision || number(&stored, "lease")? != lease.id {
            return Err(Error::Lost);
        }
        Ok(())
    }

    /// Renewal is streamed in the etcd gateway. A missing/late response is
    /// UNKNOWN, not successful renewal. Caller must discontinue guarded work.
    pub fn renew(&self, lease: &Lease) -> Result<i64> {
        self.owner(lease)?;
        let response = self
            .agent
            .post(&format!("{}/v3/lease/keepalive", self.base))
            .send_json(json!({"ID":lease.id.to_string()}))
            .map_err(|_| Error::Unavailable)?;
        let mut reader = BufReader::new(response.into_reader());
        let mut line = String::new();
        reader.read_line(&mut line).map_err(|_| Error::Unavailable)?;
        let result: Value = serde_json::from_str(&line).map_err(|_| Error::Unavailable)?;
        let body = result.get("result").ok_or(Error::Unavailable)?;
        header(body, self.cluster)?;
        if number(body, "ID")? != lease.id {
            return Err(Error::Lost);
        }
        let ttl = number(body, "TTL")?;
        if ttl <= 0 {
            return Err(Error::Lost);
        }
        self.owner(lease)?;
        Ok(ttl)
    }

    pub fn release(&self, lease: &Lease) -> Result<()> {
        self.owner(lease)?;
        let response = self.post("/v3/kv/txn", json!({
            "compare":[{"key":b64(&lease.key),"target":"CREATE","result":"EQUAL","create_revision":lease.revision.to_string()}],
            "success":[{"request_delete_range":{"key":b64(&lease.key)}}]
        }))?;
        if !transaction_succeeded(&response)? {
            return Err(Error::Lost);
        }
        // If revoke fails, the deleted lock is nevertheless no longer held.
        self.revoke(lease.id)
    }

    /// Revision 0 denotes absence; the resulting etcd revision is returned.
    pub fn state_cas(&self, old: i64, value: &str) -> Result<Option<i64>> {
        if old < 0 || value.len() > 4096 {
            return Err(Error::Invalid("invalid coordination state"));
        }
        let key = self.key("state");
        let compare = if old == 0 {
            json!({"key":b64(&key),"target":"VERSION","result":"EQUAL","version":"0"})
        } else {
            json!({"key":b64(&key),"target":"MOD","result":"EQUAL","mod_revision":old.to_string()})
        };
        let response = self.post(
            "/v3/kv/txn",
            json!({"compare":[compare],
            "success":[{"request_put":{"key":b64(&key),"value":STANDARD.encode(value)}}]}),
        )?;
        if transaction_succeeded(&response)? {
            Ok(Some(header(&response, self.cluster)?))
        } else {
            Ok(None)
        }
    }

    pub fn state_read(&self) -> Result<Option<(i64, String)>> {
        self.get(&self.key("state"))?
            .map(|kv| {
                let revision = number(&kv, "mod_revision")?;
                let bytes = kv.get("value").and_then(Value::as_str).ok_or(Error::Unavailable)?;
                let bytes = STANDARD.decode(bytes).map_err(|_| Error::Unavailable)?;
                let value = String::from_utf8(bytes).map_err(|_| Error::Unavailable)?;
                Ok((revision, value))
            })
            .transpose()
    }
    fn fixed_size(env_name: &'static str, requested: u32) -> Result<()> {
        let configured = std::env::var(env_name)
            .map_err(|_| Error::Invalid("coordinator group size must be operator-configured"))?
            .parse::<u32>()
            .map_err(|_| Error::Invalid("invalid coordinator group size"))?;
        if configured != requested || !(1..=256).contains(&configured) {
            return Err(Error::Invalid("coordinator group size mismatch"));
        }
        Ok(())
    }

    pub fn semaphore_acquire(&self, capacity: u32, ttl: i64) -> Result<Option<Lease>> {
        Self::fixed_size("RAL_COORD_SEMAPHORE_CAPACITY", capacity)?;
        if !(1..=256).contains(&capacity) {
            return Err(Error::Invalid("semaphore capacity must be 1..=256"));
        }
        for slot in 0..capacity {
            if let Some(lease) = self.acquire_key(self.key(&format!("semaphore/{slot:03}")), ttl)? {
                return Ok(Some(lease));
            }
        }
        Ok(None)
    }

    pub fn barrier_arrive(&self, group: &str, participant: &str, size: u32, ttl: i64) -> Result<(Lease, bool)> {
        Self::fixed_size("RAL_COORD_BARRIER_SIZE", size)?;
        if !(1..=256).contains(&size) || !valid_part(group) || !valid_part(participant) {
            return Err(Error::Invalid("invalid barrier group/participant/size"));
        }
        let prefix = self.key(&format!("barrier/{group}/"));
        let key = format!("{prefix}{participant}");
        let lease = self.acquire_key(key, ttl)?.ok_or(Error::Lost)?;
        let end = self.key(&format!("barrier/{group}0"));
        let result = self.post(
            "/v3/kv/range",
            json!({"key":b64(&prefix),"range_end":b64(&end),"count_only":true}),
        )?;
        let count = number(&result, "count")?;
        // This is a current observation, not a durable barrier release.
        Ok((lease, count == i64::from(size)))
    }

    /// A watch error, cancellation, or transport break is an observation gap.
    /// Never translate one into an empty change set. Revision is inclusive.
    pub fn watch_once(&self, revision: i64) -> Result<(i64, Value)> {
        if revision <= 0 {
            return Err(Error::Invalid("watch revision must be positive"));
        }
        let response = self
            .agent
            .post(&format!("{}/v3/watch", self.base))
            .send_json(json!({"create_request":{"key":b64(&self.key("state")),"start_revision":revision.to_string()}}))
            .map_err(|_| Error::Gap)?;
        let mut reader = BufReader::new(response.into_reader());
        for _ in 0..2 {
            let mut line = String::new();
            if reader.read_line(&mut line).map_err(|_| Error::Gap)? == 0 {
                return Err(Error::Gap);
            }
            let event: Value = serde_json::from_str(&line).map_err(|_| Error::Gap)?;
            let result = event.get("result").ok_or(Error::Gap)?;
            if result.get("canceled") == Some(&Value::Bool(true)) || number(result, "compact_revision").unwrap_or(0) > 0
            {
                return Err(Error::Gap);
            }
            header(result, self.cluster)?;
            if let Some(events) = result.get("events").and_then(Value::as_array) {
                let last = events.last().and_then(|event| event.get("kv")).ok_or(Error::Gap)?;
                let position = number(last, "mod_revision")?;
                if position < revision {
                    return Err(Error::Gap);
                }
                return Ok((position, Value::Array(events.clone())));
            }
        }
        Err(Error::Gap)
    }
}

/// Legacy SQLite max-accepted-token guard. This is NOT lease/effect atomicity:
/// arbitrary process suspension after owner() allows expired-holder commits.
pub(crate) fn guard(
    db: &rusqlite::Connection,
    coordinator: &str,
    table: &str,
    row: i64,
    subject: i64,
    tenant: i64,
    lease: &Lease,
) -> Result<()> {
    let generation = super::evolution::history_generation(db).map_err(|_| Error::Unavailable)?;
    let backend = Coordinator::from_env(coordinator, subject, tenant, generation.as_deref())?;
    if lease.key != backend.key("leader") || lease.cluster != backend.cluster {
        return Err(Error::Lost);
    }
    backend.owner(lease)?;
    let epoch = std::env::var("RAL_COORD_EPOCH").map_err(|_| Error::Invalid("RAL_COORD_EPOCH required"))?;
    if epoch.is_empty() || epoch.len() > 128 || !epoch.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
    {
        return Err(Error::Invalid("invalid RAL_COORD_EPOCH"));
    }
    let scope = format!("{coordinator}/{tenant}/{subject}/{table}/{row}");
    let existing: Option<(String, String, i64)> = db
        .query_row(
            "SELECT cluster, epoch, revision FROM ral_internal_fences WHERE scope = ?1",
            [&scope],
            |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)),
        )
        .optional()
        .map_err(|_| Error::Unavailable)?;
    if let Some((old_cluster, old_epoch, old_revision)) = &existing {
        if old_cluster != &lease.cluster.to_string() || old_epoch != &epoch || lease.revision < *old_revision {
            return Err(Error::Lost);
        }
    }
    if existing.is_none() {
        db.execute(
            "INSERT INTO ral_internal_fences (scope,cluster,epoch,revision) VALUES (?1,?2,?3,?4)",
            rusqlite::params![scope, lease.cluster.to_string(), epoch, lease.revision],
        )
        .map_err(|_| Error::Unavailable)?;
    } else {
        db.execute(
            "UPDATE ral_internal_fences SET revision = ?2 WHERE scope = ?1 AND revision <= ?2",
            rusqlite::params![scope, lease.revision],
        )
        .map_err(|_| Error::Unavailable)?;
    }
    Ok(())
}

/// Strict envelope parsing preserves duplicate-field rejection before the
/// existing RAL parameter decoder processes the inner JSON object.
pub(crate) fn decode_envelope(input: &[u8]) -> Result<(Lease, Vec<u8>)> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Envelope {
        fence: ClientLease,
        args: Box<serde_json::value::RawValue>,
    }
    let envelope: Envelope = serde_json::from_slice(input).map_err(|_| Error::Invalid("invalid fenced envelope"))?;
    let args = envelope.args.get().as_bytes().to_vec();
    let lease = envelope.fence;
    Ok((
        Lease {
            id: lease.id,
            revision: lease.revision,
            cluster: lease.cluster,
            key: lease.key,
        },
        args,
    ))
}

/// Request policy is checked against current SQLite authority before the
/// external coordinator call. External effects cannot be rolled back if
/// revocation races the network call; admission requires a resource-side
/// authority protocol for stronger concurrent-revocation semantics.
pub(crate) fn decode_command(request: &[u8]) -> Result<Command> {
    serde_json::from_slice(request).map_err(|_| Error::Invalid("invalid coordinator request"))
}

pub(crate) fn execute(
    name: &str,
    subject: i64,
    tenant: i64,
    generation: Option<&str>,
    request: Command,
) -> Result<Value> {
    let coordinator = Coordinator::from_env(name, subject, tenant, generation)?;
    match request {
        Command::Acquire { ttl } => Ok(json!({"lease":coordinator.acquire(ttl)?.map(lease_json)})),
        Command::Renew { lease } => Ok(json!({"ttl":coordinator.renew(&lease.into_lease(&coordinator)?)?})),
        Command::Release { lease } => {
            coordinator.release(&lease.into_lease(&coordinator)?)?;
            Ok(json!({"released":true}))
        }
        Command::StateRead => Ok(json!({"state":coordinator.state_read()?})),
        Command::StateCas { revision, value } => Ok(json!({"revision":coordinator.state_cas(revision, &value)?})),
        Command::SemaphoreAcquire { capacity, ttl } => {
            Ok(json!({"lease":coordinator.semaphore_acquire(capacity, ttl)?.map(lease_json)}))
        }
        Command::BarrierArrive {
            group,
            participant,
            size,
            ttl,
        } => {
            let (lease, observed_ready) = coordinator.barrier_arrive(&group, &participant, size, ttl)?;
            Ok(json!({"lease":lease_json(lease), "observed_ready":observed_ready}))
        }
        Command::Watch { revision } => {
            let (revision, events) = coordinator.watch_once(revision)?;
            Ok(json!({"revision":revision, "events":events}))
        }
    }
}

fn lease_json(lease: Lease) -> Value {
    json!({"id":lease.id, "revision":lease.revision, "cluster":lease.cluster, "key":lease.key})
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ClientLease {
    id: i64,
    revision: i64,
    cluster: u64,
    key: String,
}

impl ClientLease {
    fn into_lease(self, coordinator: &Coordinator) -> Result<Lease> {
        if !self.key.starts_with(&coordinator.prefix) || self.key.len() > 768 {
            return Err(Error::Lost);
        }
        Ok(Lease {
            id: self.id,
            revision: self.revision,
            cluster: self.cluster,
            key: self.key,
        })
    }
}

#[derive(serde::Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum Command {
    Acquire {
        ttl: i64,
    },
    Renew {
        lease: ClientLease,
    },
    Release {
        lease: ClientLease,
    },
    StateRead,
    StateCas {
        revision: i64,
        value: String,
    },
    SemaphoreAcquire {
        capacity: u32,
        ttl: i64,
    },
    BarrierArrive {
        group: String,
        participant: String,
        size: u32,
        ttl: i64,
    },
    Watch {
        revision: i64,
    },
}
impl Command {
    pub(crate) fn action(&self) -> &'static str {
        if matches!(self, Self::StateRead | Self::Watch { .. }) {
            "read"
        } else {
            "write"
        }
    }
}

fn valid_part(part: &str) -> bool {
    !part.is_empty() && part.len() <= 64 && part.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

#[cfg(test)]
mod real_etcd_tests {
    use super::*;

    #[test]
    fn transaction_default_false_is_a_conflict_not_transport_failure() {
        assert!(!transaction_succeeded(&json!({})).unwrap());
        assert!(!transaction_succeeded(&json!({"succeeded": false})).unwrap());
        assert!(transaction_succeeded(&json!({"succeeded": true})).unwrap());
        for invalid in [Value::Null, json!(0), json!("false")] {
            assert!(matches!(
                transaction_succeeded(&json!({"succeeded": invalid})),
                Err(Error::Unavailable)
            ));
        }
    }

    /// Opt-in: requires a disposable real etcd v3.5+ gateway and an
    /// operator-supplied, unique namespace/cluster/epoch. This deliberately
    /// demonstrates the cross-store gap rather than asserting a false
    /// expired-holder-never-commits guarantee.
    #[test]
    #[ignore = "requires real etcd v3.5+ gateway; no service is started by the test"]
    fn pause_after_lease_read_before_sqlite_commit() {
        let backend = Coordinator::from_env("PausedLeader", 1, 0, None).unwrap();
        let db = rusqlite::Connection::open_in_memory().unwrap();
        db.execute_batch(super::super::FENCES_SCHEMA).unwrap();
        db.execute_batch("CREATE TABLE protected (value INTEGER NOT NULL); INSERT INTO protected VALUES (0);")
            .unwrap();
        let old = backend.acquire(5).unwrap().expect("fresh coordinator namespace");
        db.execute_batch("BEGIN IMMEDIATE").unwrap();
        guard(&db, "PausedLeader", "Resource", 1, 1, 0, &old).unwrap();
        db.execute("UPDATE protected SET value = 1", []).unwrap();
        // The owner read is complete; SQLite has not yet committed. A lease
        // expires while this protected resource transaction is paused.
        std::thread::sleep(Duration::from_secs(7));
        db.execute_batch("COMMIT").unwrap();
        let committed: i64 = db
            .query_row("SELECT value FROM protected", [], |row| row.get(0))
            .unwrap();
        assert_eq!(
            committed, 1,
            "counterexample: expired old holder committed its resource effect"
        );
        let deadline = std::time::Instant::now() + Duration::from_secs(20);
        let next = loop {
            if let Some(lease) = backend.acquire(5).unwrap() {
                break lease;
            }
            assert!(
                std::time::Instant::now() < deadline,
                "etcd lease did not expire in test window"
            );
            std::thread::sleep(Duration::from_millis(250));
        };
        assert!(next.revision > old.revision);
        db.execute_batch("BEGIN IMMEDIATE").unwrap();
        guard(&db, "PausedLeader", "Resource", 1, 1, 0, &next).unwrap();
        db.execute_batch("COMMIT").unwrap();
        assert!(matches!(
            guard(&db, "PausedLeader", "Resource", 1, 1, 0, &old),
            Err(Error::Lost)
        ));
    }
}
