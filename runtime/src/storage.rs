//! Opt-in local SQLite/filesystem storage profile. SQL is fixed; the source cannot
//! name paths or inject SQL. The DB and filesystem are intentionally NOT one transaction.
use super::{database_error, evolution, secrets, security, Failure, Principal};
use rusqlite::{params, Connection, OptionalExtension};
use serde::de::{DeserializeSeed, Error as _, MapAccess, Visitor};
use serde_json::{json, Map, Value};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

pub struct ObjectStore {
    pub name: &'static str,
    pub max_bytes: i64,
    pub quota_bytes: i64,
    pub read_roles: &'static [i64],
    pub write_roles: &'static [i64],
}

pub const SCHEMAS: &[(&str, &str)] = &[
    ("ral_internal_storage_clock", "CREATE TABLE \"ral_internal_storage_clock\" (\"store\" TEXT PRIMARY KEY, \"generation\" INTEGER NOT NULL CHECK (\"generation\" >= 0)) WITHOUT ROWID"),
    // Legacy tenant-zero subject IDs retain their existing namespace; other
    // tenants receive persistent negative IDs so no subject may alias them.
    ("ral_internal_storage_namespace", "CREATE TABLE \"ral_internal_storage_namespace\" (\"id\" INTEGER PRIMARY KEY CHECK (\"id\" < 0), \"tenant\" INTEGER NOT NULL CHECK (\"tenant\" > 0), \"subject\" INTEGER NOT NULL CHECK (\"subject\" >= 0))"),
    ("ral_internal_storage_namespace_identity", "CREATE UNIQUE INDEX \"ral_internal_storage_namespace_identity\" ON \"ral_internal_storage_namespace\" (\"tenant\", \"subject\")"),
    ("ral_internal_storage_tenant_clock", "CREATE TABLE \"ral_internal_storage_tenant_clock\" (\"store\" TEXT NOT NULL, \"subject\" INTEGER NOT NULL CHECK (\"subject\" < 0), \"generation\" INTEGER NOT NULL CHECK (\"generation\" >= 0), PRIMARY KEY (\"store\", \"subject\")) WITHOUT ROWID"),
    ("ral_internal_storage_cache", "CREATE TABLE \"ral_internal_storage_cache\" (\"store\" TEXT NOT NULL, \"subject\" INTEGER NOT NULL, \"key\" TEXT NOT NULL, \"generation\" INTEGER NOT NULL, \"value\" TEXT NOT NULL, \"fresh_until\" INTEGER NOT NULL, \"stale_until\" INTEGER NOT NULL, PRIMARY KEY (\"store\", \"subject\", \"key\")) WITHOUT ROWID"),
    ("ral_internal_storage_quota", "CREATE TABLE \"ral_internal_storage_quota\" (\"store\" TEXT NOT NULL, \"subject\" INTEGER NOT NULL, \"used\" INTEGER NOT NULL CHECK (\"used\" >= 0), \"reserved\" INTEGER NOT NULL CHECK (\"reserved\" >= 0), PRIMARY KEY (\"store\", \"subject\")) WITHOUT ROWID"),
    ("ral_internal_storage_reservation", "CREATE TABLE \"ral_internal_storage_reservation\" (\"store\" TEXT NOT NULL, \"subject\" INTEGER NOT NULL, \"key\" TEXT NOT NULL, \"amount\" INTEGER NOT NULL CHECK (\"amount\" > 0), \"state\" TEXT NOT NULL CHECK (\"state\" IN ('reserved','consumed','returned')), PRIMARY KEY (\"store\", \"subject\", \"key\")) WITHOUT ROWID"),
    ("ral_internal_storage_object", "CREATE TABLE \"ral_internal_storage_object\" (\"store\" TEXT NOT NULL, \"subject\" INTEGER NOT NULL, \"id\" TEXT NOT NULL, \"version\" INTEGER NOT NULL CHECK (\"version\" > 0), \"state\" TEXT NOT NULL CHECK (\"state\" IN ('staged','publishing','ready','deleted')), \"received\" INTEGER NOT NULL CHECK (\"received\" >= 0), \"digest\" TEXT, \"generation\" INTEGER NOT NULL, PRIMARY KEY (\"store\", \"subject\", \"id\")) WITHOUT ROWID"),
    ("ral_internal_storage_rate", "CREATE TABLE \"ral_internal_storage_rate\" (\"store\" TEXT NOT NULL, \"subject\" INTEGER NOT NULL, \"key\" TEXT NOT NULL, \"window\" INTEGER NOT NULL, \"count\" INTEGER NOT NULL, PRIMARY KEY (\"store\", \"subject\", \"key\")) WITHOUT ROWID"),
    ("ral_internal_storage_flight", "CREATE TABLE \"ral_internal_storage_flight\" (\"store\" TEXT NOT NULL, \"subject\" INTEGER NOT NULL, \"key\" TEXT NOT NULL, \"generation\" INTEGER NOT NULL, \"token\" INTEGER NOT NULL CHECK (\"token\" > 0), \"lease_until\" INTEGER NOT NULL, PRIMARY KEY (\"store\", \"subject\", \"key\")) WITHOUT ROWID"),
];

struct StorageInput(&'static [&'static str]);
impl<'de> DeserializeSeed<'de> for StorageInput {
    type Value = Value;
    fn deserialize<D: serde::Deserializer<'de>>(self, decoder: D) -> Result<Value, D::Error> {
        decoder.deserialize_map(self)
    }
}
impl<'de> Visitor<'de> for StorageInput {
    type Value = Value;
    fn expecting(&self, fmt: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        fmt.write_str("a closed storage request object")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut input: A) -> Result<Value, A::Error> {
        let mut fields = Map::new();
        while let Some(key) = input.next_key::<String>()? {
            if !self.0.contains(&key.as_str()) {
                return Err(A::Error::custom("unexpected storage field"));
            }
            if fields.contains_key(&key) {
                return Err(A::Error::custom("duplicate storage field"));
            }
            let value = input.next_value::<Value>()?;
            if !value.is_number() && !value.is_string() {
                return Err(A::Error::custom("storage fields must be scalar"));
            }
            fields.insert(key, value);
        }
        Ok(Value::Object(fields))
    }
}
pub(super) fn decode(operation: &str, body: &[u8]) -> Result<Value, Failure> {
    let allowed: &'static [&'static str] = match operation {
        "cache_get" | "cache_delete" => &["key"],
        "cache_put" => &["key", "value", "generation", "ttl", "stale", "flight_token"],
        "cache_fetch" => &["key", "seconds"],
        "cache_cas" => &["key", "value", "generation", "ttl", "stale", "expected", "flight_token"],
        "cache_invalidate" | "quota" => &[],
        "flight_claim" => &["key", "seconds"],
        "flight_release" => &["key", "token"],
        "rate" => &["key", "limit", "seconds"],
        "reserve" => &["key", "amount"],
        "consume" | "return" => &["key"],
        "begin" | "read" | "checksum" | "delete" | "abort" => &["id"],
        "part" => &["id", "offset", "hex"],
        "finish" => &["id", "sha256"],
        "range" => &["id", "start", "end"],
        "replace" => &["id", "expected_version", "hex"],
        "list" => &["after", "limit"],
        "link_issue" => &["id", "seconds"],
        "delegate" => &["id", "action", "seconds"],
        _ => return Err(Failure::new(404, "not_found", "unknown storage operation")),
    };
    let mut decoder = serde_json::Deserializer::from_slice(body);
    let value = StorageInput(allowed)
        .deserialize(&mut decoder)
        .map_err(|_| invalid("invalid or ambiguous storage request"))?;
    decoder.end().map_err(|_| invalid("trailing storage request data"))?;
    Ok(value)
}

fn invalid(message: &'static str) -> Failure {
    Failure::new(400, "invalid_storage_input", message)
}
fn conflict(message: &'static str) -> Failure {
    Failure::new(409, "storage_conflict", message)
}
fn io(error: std::io::Error) -> Failure {
    Failure::new(503, "storage_io", format!("object storage unavailable: {error}"))
}
fn now() -> Result<i64, Failure> {
    i64::try_from(
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|_| Failure::internal("system time before epoch"))?
            .as_secs(),
    )
    .map_err(|_| Failure::internal("system time out of range"))
}
#[derive(Clone, Copy)]
pub(super) struct StorageAuthority {
    identity: security::Identity,
    owner: i64,
}
fn namespace(db: &Connection, identity: security::Identity) -> Result<i64, Failure> {
    if identity.tenant == 0 {
        return Ok(identity.subject);
    }
    if let Some(owner) = db
        .query_row(
            "SELECT id FROM ral_internal_storage_namespace WHERE tenant=?1 AND subject=?2",
            params![identity.tenant, identity.subject],
            |r| r.get(0),
        )
        .optional()
        .map_err(database_error)?
    {
        return Ok(owner);
    }
    let smallest: Option<i64> = db
        .query_row("SELECT MIN(id) FROM ral_internal_storage_namespace", [], |r| r.get(0))
        .map_err(database_error)?;
    let owner = smallest
        .unwrap_or(0)
        .checked_sub(1)
        .ok_or_else(|| Failure::internal("storage namespace exhausted"))?;
    db.execute(
        "INSERT INTO ral_internal_storage_namespace (id,tenant,subject) VALUES (?1,?2,?3)",
        params![owner, identity.tenant, identity.subject],
    )
    .map_err(database_error)?;
    Ok(owner)
}
pub(super) fn identity(
    db: &Connection,
    principal: Principal,
    store: &ObjectStore,
    operation: &str,
    input: &Value,
) -> Result<StorageAuthority, Failure> {
    let resource = if operation == "replace-bytes" {
        format!("storage/{}/{}", store.name, text(input, "id")?)
    } else if operation == "link_open" {
        let token = text(input, "token")?;
        let id = token.split('.').nth(1).ok_or_else(|| invalid("invalid signed link"))?;
        if id.is_empty() || id.len() > 64 || !id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-') {
            return Err(invalid("invalid signed link"));
        }
        format!("storage/{}/{id}", store.name)
    } else if let Some(id) = input.get("id") {
        format!(
            "storage/{}/{}",
            store.name,
            id.as_str().ok_or_else(|| invalid("invalid object id"))?
        )
    } else {
        format!("storage/{}", store.name)
    };
    // cache_fetch can acquire a flight lease and therefore needs write authority.
    let action = if matches!(
        operation,
        "cache_get" | "quota" | "read" | "range" | "checksum" | "list" | "link_issue" | "link_open"
    ) {
        "read"
    } else {
        "write"
    };
    let identity = security::authorize_named_resource(
        db,
        principal,
        &resource,
        action,
        if action == "read" {
            store.read_roles
        } else {
            store.write_roles
        },
    )?;
    Ok(StorageAuthority {
        identity,
        owner: namespace(db, identity)?,
    })
}

/// An object-scoped capability can delegate only a narrower read/write action;
/// no cache, quota or unrelated object namespace is inherited.
pub(super) fn delegate(
    db: &Connection,
    store: &ObjectStore,
    principal: Principal,
    input: &Value,
) -> Result<Value, Failure> {
    let id = text(input, "id")?;
    if id.len() > 64 || !id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-') {
        return Err(invalid("invalid object id"));
    }
    let action = text(input, "action")?;
    if !matches!(action, "read" | "write") {
        return Err(invalid("delegation action must be read or write"));
    }
    let seconds = integer(input, "seconds")?;
    let resource = format!("storage/{}/{id}", store.name);
    security::delegate_named(
        db,
        principal,
        &resource,
        action,
        if action == "read" {
            store.read_roles
        } else {
            store.write_roles
        },
        seconds,
    )
}
fn text<'a>(value: &'a Value, name: &str) -> Result<&'a str, Failure> {
    value
        .get(name)
        .and_then(Value::as_str)
        .filter(|v| !v.is_empty() && v.len() <= 128)
        .ok_or_else(|| invalid("missing or invalid storage string"))
}
fn integer(value: &Value, name: &str) -> Result<i64, Failure> {
    value
        .get(name)
        .and_then(Value::as_i64)
        .filter(|n| *n >= 0)
        .ok_or_else(|| invalid("missing or invalid nonnegative integer"))
}
fn payload(value: &Value) -> Result<Vec<u8>, Failure> {
    let encoded = value
        .get("hex")
        .and_then(Value::as_str)
        .filter(|s| s.len() <= 131072)
        .ok_or_else(|| invalid("missing or oversized bounded hex payload"))?;
    unhex(encoded)
}
fn generation(db: &Connection, store: &ObjectStore, owner: i64) -> Result<i64, Failure> {
    if owner >= 0 {
        db.query_row(
            "SELECT generation FROM ral_internal_storage_clock WHERE store=?1",
            [store.name],
            |r| r.get(0),
        )
        .map_err(database_error)
    } else {
        db.execute(
            "INSERT OR IGNORE INTO ral_internal_storage_tenant_clock VALUES (?1,?2,0)",
            params![store.name, owner],
        )
        .map_err(database_error)?;
        db.query_row(
            "SELECT generation FROM ral_internal_storage_tenant_clock WHERE store=?1 AND subject=?2",
            params![store.name, owner],
            |r| r.get(0),
        )
        .map_err(database_error)
    }
}
fn quota_row(db: &Connection, store: &ObjectStore, owner: i64) -> Result<(i64, i64), Failure> {
    db.execute(
        "INSERT OR IGNORE INTO ral_internal_storage_quota VALUES (?1,?2,0,0)",
        params![store.name, owner],
    )
    .map_err(database_error)?;
    db.query_row(
        "SELECT used,reserved FROM ral_internal_storage_quota WHERE store=?1 AND subject=?2",
        params![store.name, owner],
        |r| Ok((r.get(0)?, r.get(1)?)),
    )
    .map_err(database_error)
}
fn reserve(
    db: &Connection,
    store: &ObjectStore,
    owner: i64,
    key: &str,
    amount: i64,
    internal: bool,
) -> Result<Value, Failure> {
    if amount <= 0 || amount > store.quota_bytes || (!internal && key.starts_with("@object:")) {
        return Err(invalid("reservation outside quota or reserved key namespace"));
    }
    let previous: Option<(i64, String)> = db
        .query_row(
            "SELECT amount,state FROM ral_internal_storage_reservation WHERE store=?1 AND subject=?2 AND key=?3",
            params![store.name, owner, key],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()
        .map_err(database_error)?;
    if let Some((old, state)) = previous {
        if old != amount {
            return Err(conflict("reservation key reused with different amount"));
        }
        return Ok(json!({"state":state,"amount":old}));
    }
    let (used, held) = quota_row(db, store, owner)?;
    if used
        .checked_add(held)
        .and_then(|n| n.checked_add(amount))
        .is_none_or(|n| n > store.quota_bytes)
    {
        return Err(Failure::new(429, "quota_exceeded", "quota exhausted"));
    }
    db.execute(
        "UPDATE ral_internal_storage_quota SET reserved=reserved+?3 WHERE store=?1 AND subject=?2",
        params![store.name, owner, amount],
    )
    .map_err(database_error)?;
    db.execute(
        "INSERT INTO ral_internal_storage_reservation VALUES (?1,?2,?3,?4,'reserved')",
        params![store.name, owner, key, amount],
    )
    .map_err(database_error)?;
    Ok(json!({"state":"reserved","amount":amount}))
}
fn settle(db: &Connection, store: &ObjectStore, owner: i64, key: &str, action: &str) -> Result<Value, Failure> {
    let (amount, state): (i64, String) = db
        .query_row(
            "SELECT amount,state FROM ral_internal_storage_reservation WHERE store=?1 AND subject=?2 AND key=?3",
            params![store.name, owner, key],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()
        .map_err(database_error)?
        .ok_or_else(|| Failure::new(404, "not_found", "reservation missing"))?;
    if state == action {
        return Ok(json!({"state":state,"amount":amount}));
    }
    if state != "reserved" {
        return Err(conflict("reservation already settled in another way"));
    }
    db.execute(
        "UPDATE ral_internal_storage_quota SET reserved=reserved-?3, used=used+?4 WHERE store=?1 AND subject=?2",
        params![store.name, owner, amount, if action == "consumed" { amount } else { 0 }],
    )
    .map_err(database_error)?;
    db.execute(
        "UPDATE ral_internal_storage_reservation SET state=?4 WHERE store=?1 AND subject=?2 AND key=?3",
        params![store.name, owner, key, action],
    )
    .map_err(database_error)?;
    Ok(json!({"state":action,"amount":amount}))
}
fn object_path(
    db_path: &Path,
    store: &ObjectStore,
    owner: i64,
    id: &str,
    version: i64,
    staged: bool,
) -> Result<PathBuf, Failure> {
    if id.is_empty() || id.len() > 64 || !id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-') {
        return Err(invalid("object id must be 1..64 ASCII letters, digits, _ or -"));
    }
    let root = PathBuf::from(format!("{}.ral-objects", db_path.display()));
    let store_dir = root.join(store.name);
    let dir = store_dir.join(owner.to_string());
    for component in [&root, &store_dir, &dir] {
        if let Err(error) = fs::create_dir(component) {
            if error.kind() != std::io::ErrorKind::AlreadyExists {
                return Err(io(error));
            }
        }
        let metadata = fs::symlink_metadata(component).map_err(io)?;
        if !metadata.is_dir() || metadata.file_type().is_symlink() {
            return Err(Failure::new(
                503,
                "storage_io",
                "object directory must not be a symlink",
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if metadata.permissions().mode() & 0o077 != 0 {
                fs::set_permissions(component, fs::Permissions::from_mode(0o700)).map_err(io)?;
            }
        }
    }
    Ok(dir.join(format!("{id}.{version}.{}", if staged { "stage" } else { "data" })))
}
fn meta(
    db: &Connection,
    store: &ObjectStore,
    owner: i64,
    id: &str,
) -> Result<(i64, String, i64, Option<String>, i64), Failure> {
    db.query_row("SELECT version,state,received,digest,generation FROM ral_internal_storage_object WHERE store=?1 AND subject=?2 AND id=?3",params![store.name,owner,id],|r|Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?))).optional().map_err(database_error)?
        .ok_or_else(|| Failure::new(404,"not_found","object missing"))
}
fn hex(bytes: &[u8]) -> String {
    const D: &[u8; 16] = b"0123456789abcdef";
    let mut result = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        result.push(D[(b >> 4) as usize] as char);
        result.push(D[(b & 15) as usize] as char);
    }
    result
}
fn unhex(s: &str) -> Result<Vec<u8>, Failure> {
    if s.len() % 2 != 0 || s.len() > 131072 {
        return Err(invalid("invalid bounded hex payload"));
    }
    s.as_bytes()
        .chunks_exact(2)
        .map(|pair| {
            let digit = |b: u8| match b {
                b'0'..=b'9' => Some(b - b'0'),
                b'a'..=b'f' => Some(b - b'a' + 10),
                _ => None,
            };
            Ok((digit(pair[0]).ok_or_else(|| invalid("invalid hex payload"))? << 4)
                | digit(pair[1]).ok_or_else(|| invalid("invalid hex payload"))?)
        })
        .collect()
}
fn link_secret(secret: Option<&secrets::Secret>) -> Result<&secrets::Secret, Failure> {
    secret.ok_or_else(|| {
        Failure::new(
            503,
            "signing_unavailable",
            "operator storage link secret not configured",
        )
    })
}
fn link_message(
    db: &Connection,
    store: &ObjectStore,
    identity: security::Identity,
    id: &str,
    version: i64,
    generation: i64,
    expiry: i64,
) -> Result<String, Failure> {
    let history = evolution::history_generation(db)
        .map_err(Failure::internal)?
        .unwrap_or_else(|| "legacy".to_owned());
    // The issuing bearer/capability is part of the MAC preimage, so a link
    // cannot be laundered through another live principal after issuer revocation.
    Ok(format!(
        "{}|{}|{}|{}|{id}|{version}|{generation}|{expiry}|read|{}:{history}|{}|{}",
        store.name,
        identity.subject,
        identity.tenant,
        identity.epoch,
        history.len(),
        identity.bearer.as_ref().map(|digest| hex(digest)).unwrap_or_default(),
        identity
            .capability
            .as_ref()
            .map(|digest| hex(digest))
            .unwrap_or_default()
    ))
}
fn digest(data: &[u8]) -> String {
    hex(&secrets::sha256(data))
}
fn read_file(path: &Path, limit: usize) -> Result<Vec<u8>, Failure> {
    let f = File::open(path).map_err(io)?;
    let mut data = Vec::new();
    f.take((limit + 1) as u64).read_to_end(&mut data).map_err(io)?;
    if data.len() > limit {
        return Err(Failure::internal("stored object exceeds declared bound"));
    }
    Ok(data)
}
fn recover(
    db: &Connection,
    db_path: &Path,
    store: &ObjectStore,
    owner: i64,
    id: &str,
    version: i64,
    state: &str,
    size: i64,
    hash: Option<&str>,
) -> Result<(), Failure> {
    if state != "publishing" {
        return Ok(());
    }
    let final_path = object_path(db_path, store, owner, id, version, false)?;
    let stage_path = object_path(db_path, store, owner, id, version, true)?;
    if !final_path.exists() {
        if !stage_path.exists() {
            return Err(Failure::new(
                503,
                "recovery_pending",
                "published object bytes unavailable",
            ));
        }
        fs::rename(&stage_path, &final_path).map_err(io)?;
    }
    let bytes = read_file(&final_path, store.max_bytes as usize)?;
    if bytes.len() as i64 != size || hash != Some(digest(&bytes).as_str()) {
        return Err(Failure::new(
            503,
            "recovery_pending",
            "published object checksum mismatch",
        ));
    }
    File::open(
        final_path
            .parent()
            .ok_or_else(|| Failure::internal("object directory missing"))?,
    )
    .map_err(io)?
    .sync_all()
    .map_err(io)?;
    db.execute("UPDATE ral_internal_storage_object SET state='ready' WHERE store=?1 AND subject=?2 AND id=?3 AND version=?4 AND state='publishing'",params![store.name,owner,id,version]).map_err(database_error)?;
    Ok(())
}

fn replace_bytes(
    db: &Connection,
    path: &Path,
    store: &ObjectStore,
    owner: i64,
    id: &str,
    expected: i64,
    bytes: &[u8],
) -> Result<Value, Failure> {
    if bytes.is_empty() || bytes.len() as i64 > store.max_bytes {
        return Err(invalid("replacement outside object bounds"));
    }
    let (old_version, state, old_size, _, _) = meta(db, store, owner, id)?;
    if state != "ready" || old_version != expected {
        return Err(conflict("object version mismatch"));
    }
    let new_version = old_version
        .checked_add(1)
        .ok_or_else(|| conflict("object version exhausted"))?;
    let new_size = bytes.len() as i64;
    let (used, held) = quota_row(db, store, owner)?;
    let next = used
        .checked_sub(old_size)
        .and_then(|n| n.checked_add(new_size))
        .ok_or_else(|| Failure::internal("invalid object quota"))?;
    if next.checked_add(held).is_none_or(|n| n > store.quota_bytes) {
        return Err(Failure::new(429, "quota_exceeded", "replacement exceeds quota"));
    }
    let stage = object_path(path, store, owner, id, new_version, true)?;
    let final_path = object_path(path, store, owner, id, new_version, false)?;
    let mut file = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .open(&stage)
        .map_err(io)?;
    file.write_all(bytes).map_err(io)?;
    file.sync_all().map_err(io)?;
    fs::rename(&stage, &final_path).map_err(io)?;
    File::open(
        final_path
            .parent()
            .ok_or_else(|| Failure::internal("object directory missing"))?,
    )
    .map_err(io)?
    .sync_all()
    .map_err(io)?;
    let hash = digest(bytes);
    db.execute(
        "UPDATE ral_internal_storage_quota SET used=?3 WHERE store=?1 AND subject=?2",
        params![store.name, owner, next],
    )
    .map_err(database_error)?;
    db.execute("UPDATE ral_internal_storage_object SET version=?4,received=?5,digest=?6 WHERE store=?1 AND subject=?2 AND id=?3 AND version=?7 AND state='ready'",params![store.name,owner,id,new_version,new_size,hash,old_version]).map_err(database_error)?;
    Ok(json!({"version":new_version,"size":new_size,"sha256":hash}))
}

/// Closed raw-byte route for a full-sized conditional replacement (JSON hex
/// would double the payload past the 64-KiB HTTP cap).
pub(super) fn replace_binary(
    db: &Connection,
    path: &Path,
    store: &ObjectStore,
    authorized: StorageAuthority,
    id: &str,
    expected: i64,
    bytes: &[u8],
) -> Result<Value, Failure> {
    replace_bytes(db, path, store, authorized.owner, id, expected, bytes)
}

/// The caller holds BEGIN IMMEDIATE and has authenticated the current subject
/// in that transaction before consulting history, cache or object receipts.
pub(super) fn handle(
    db: &Connection,
    path: &Path,
    store: &ObjectStore,
    authorized: StorageAuthority,
    secret: Option<&secrets::Secret>,
    operation: &str,
    input: &Value,
) -> Result<Value, Failure> {
    let owner = authorized.owner;
    let current = generation(db, store, owner)?;
    match operation {
        "cache_get" => {
            let key = text(input, "key")?;
            let value:Option<(String,i64,i64,i64)>=db.query_row("SELECT value,fresh_until,stale_until,generation FROM ral_internal_storage_cache WHERE store=?1 AND subject=?2 AND key=?3",params![store.name,owner,key],|r|Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?))).optional().map_err(database_error)?;
            match value {
                Some((v, fresh, stale, gen)) if gen == current && stale > now()? => {
                    Ok(json!({"state":if fresh>now()? {"fresh"} else {"stale"},"value":v,"generation":gen}))
                }
                _ => Ok(json!({"state":"miss","generation":current})),
            }
        }
        "cache_fetch" => {
            let key = text(input, "key")?;
            let seconds = integer(input, "seconds")?;
            if seconds == 0 || seconds > 60 {
                return Err(invalid("single-flight lease must be 1..60 seconds"));
            }
            let mut cached = handle(db, path, store, authorized, secret, "cache_get", &json!({"key":key}))?;
            if cached["state"] == "fresh" {
                return Ok(cached);
            }
            let claim = handle(db, path, store, authorized, secret, "flight_claim", input)?;
            let result = cached
                .as_object_mut()
                .ok_or_else(|| Failure::internal("invalid cache result"))?;
            let Value::Object(claim) = claim else {
                return Err(Failure::internal("invalid flight claim"));
            };
            for (name, value) in claim {
                result.insert(name, value);
            }
            Ok(cached)
        }
        "cache_put" | "cache_cas" => {
            let key = text(input, "key")?;
            let value = text(input, "value")?;
            let ttl = integer(input, "ttl")?;
            let stale = integer(input, "stale")?;
            if ttl == 0 || ttl > 86400 || stale > 86400 {
                return Err(invalid("cache TTL or stale window out of bounds"));
            }
            let gen = integer(input, "generation")?;
            if gen != current {
                return Err(conflict("cache generation changed"));
            }
            let timestamp = now()?;
            let fresh = timestamp
                .checked_add(ttl)
                .ok_or_else(|| invalid("cache expiry overflow"))?;
            let until = fresh
                .checked_add(stale)
                .ok_or_else(|| invalid("cache expiry overflow"))?;
            if input.get("flight_token").is_some() {
                let token = integer(input, "flight_token")?;
                let active:bool=db.query_row("SELECT EXISTS(SELECT 1 FROM ral_internal_storage_flight WHERE store=?1 AND subject=?2 AND key=?3 AND generation=?4 AND token=?5 AND lease_until>?6)",params![store.name,owner,key,gen,token,timestamp],|r|r.get(0)).map_err(database_error)?;
                if !active {
                    return Err(conflict("single-flight claim expired or superseded"));
                }
            }
            if operation == "cache_cas" {
                let expected = text(input, "expected")?;
                let old:Option<String>=db.query_row("SELECT value FROM ral_internal_storage_cache WHERE store=?1 AND subject=?2 AND key=?3 AND generation=?4 AND stale_until>?5",params![store.name,owner,key,gen,timestamp],|r|r.get(0)).optional().map_err(database_error)?;
                if old.as_deref() != Some(expected) {
                    return Err(conflict("cache CAS failed"));
                }
            }
            db.execute("INSERT INTO ral_internal_storage_cache VALUES (?1,?2,?3,?4,?5,?6,?7) ON CONFLICT(store,subject,key) DO UPDATE SET generation=excluded.generation,value=excluded.value,fresh_until=excluded.fresh_until,stale_until=excluded.stale_until",params![store.name,owner,key,gen,value,fresh,until]).map_err(database_error)?;
            if input.get("flight_token").is_some() {
                db.execute("UPDATE ral_internal_storage_flight SET lease_until=0 WHERE store=?1 AND subject=?2 AND key=?3 AND token=?4 AND generation=?5",params![store.name,owner,key,integer(input,"flight_token")?,gen]).map_err(database_error)?;
            }
            Ok(json!({"generation":gen,"fresh_until":fresh,"stale_until":until}))
        }
        "cache_delete" => {
            db.execute(
                "DELETE FROM ral_internal_storage_cache WHERE store=?1 AND subject=?2 AND key=?3",
                params![store.name, owner, text(input, "key")?],
            )
            .map_err(database_error)?;
            Ok(json!({"deleted":true}))
        }
        "cache_invalidate" => {
            let changed=if owner>=0 {
                db.execute("UPDATE ral_internal_storage_clock SET generation=generation+1 WHERE store=?1 AND generation<?2",params![store.name,i64::MAX])
            } else {
                db.execute("UPDATE ral_internal_storage_tenant_clock SET generation=generation+1 WHERE store=?1 AND subject=?2 AND generation<?3",params![store.name,owner,i64::MAX])
            }.map_err(database_error)?;
            if changed != 1 {
                return Err(Failure::internal("cache generation exhausted"));
            }
            Ok(json!({"generation":generation(db,store,owner)?}))
        }
        "flight_claim" => {
            let key = text(input, "key")?;
            let lease = integer(input, "seconds")?;
            if lease == 0 || lease > 60 {
                return Err(invalid("single-flight lease must be 1..60 seconds"));
            }
            let timestamp = now()?;
            let old:Option<(i64,i64,i64)>=db.query_row("SELECT generation,token,lease_until FROM ral_internal_storage_flight WHERE store=?1 AND subject=?2 AND key=?3",params![store.name,owner,key],|r|Ok((r.get(0)?,r.get(1)?,r.get(2)?))).optional().map_err(database_error)?;
            if let Some((gen, token, until)) = old {
                if gen == current && until > timestamp {
                    return Ok(json!({"leader":false,"retry_after":until}));
                }
                if token == i64::MAX {
                    return Err(Failure::internal("single-flight token exhausted"));
                }
            }
            let token = old.map_or(1, |(_, n, _)| n + 1);
            let until = timestamp
                .checked_add(lease)
                .ok_or_else(|| invalid("single-flight deadline overflow"))?;
            db.execute("INSERT INTO ral_internal_storage_flight VALUES (?1,?2,?3,?4,?5,?6) ON CONFLICT(store,subject,key) DO UPDATE SET generation=excluded.generation,token=excluded.token,lease_until=excluded.lease_until",params![store.name,owner,key,current,token,until]).map_err(database_error)?;
            Ok(json!({"leader":true,"token":token,"generation":current,"lease_until":until}))
        }
        "flight_release" => {
            let key = text(input, "key")?;
            let token = integer(input, "token")?;
            let removed=db.execute("DELETE FROM ral_internal_storage_flight WHERE store=?1 AND subject=?2 AND key=?3 AND token=?4 AND generation=?5",params![store.name,owner,key,token,current]).map_err(database_error)?;
            Ok(json!({"released":removed==1}))
        }
        "rate" => {
            let key = text(input, "key")?;
            let max = integer(input, "limit")?;
            let seconds = integer(input, "seconds")?;
            if max == 0 || max > 1_000_000 || seconds == 0 || seconds > 86400 {
                return Err(invalid("invalid rate window"));
            }
            let window = now()?.div_euclid(seconds);
            db.execute("INSERT INTO ral_internal_storage_rate VALUES (?1,?2,?3,?4,0) ON CONFLICT(store,subject,key) DO UPDATE SET window=excluded.window,count=CASE WHEN window=excluded.window THEN count ELSE 0 END",params![store.name,owner,key,window]).map_err(database_error)?;
            let changed=db.execute("UPDATE ral_internal_storage_rate SET count=count+1 WHERE store=?1 AND subject=?2 AND key=?3 AND count<?4",params![store.name,owner,key,max]).map_err(database_error)?;
            if changed == 0 {
                return Err(Failure::new(429, "rate_limited", "rate window exhausted"));
            }
            Ok(json!({"allowed":true,"window":window}))
        }
        "quota" => {
            let (used, reserved) = quota_row(db, store, owner)?;
            Ok(json!({"used":used,"reserved":reserved,"limit":store.quota_bytes}))
        }
        "reserve" => reserve(db, store, owner, text(input, "key")?, integer(input, "amount")?, false),
        "consume" | "return" => {
            let key = text(input, "key")?;
            if key.starts_with("@object:") {
                return Err(invalid("object reservation is managed by multipart lifecycle"));
            }
            settle(
                db,
                store,
                owner,
                key,
                if operation == "consume" { "consumed" } else { "returned" },
            )
        }
        "begin" => {
            let id = text(input, "id")?;
            let existing:Option<(i64,String,i64,Option<String>,i64)>=db.query_row("SELECT version,state,received,digest,generation FROM ral_internal_storage_object WHERE store=?1 AND subject=?2 AND id=?3",params![store.name,owner,id],|r|Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?))).optional().map_err(database_error)?;
            if let Some((version, state, received, _, _)) = existing {
                if state == "staged" {
                    return Ok(json!({"version":version,"received":received}));
                }
                return Err(conflict("object already exists; use replace with expected version"));
            }
            reserve(db, store, owner, &format!("@object:{id}"), store.max_bytes, true)?;
            let stage = object_path(path, store, owner, id, 1, true)?;
            OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(true)
                .open(stage)
                .map_err(io)?
                .sync_all()
                .map_err(io)?;
            db.execute(
                "INSERT INTO ral_internal_storage_object VALUES (?1,?2,?3,1,'staged',0,NULL,?4)",
                params![store.name, owner, id, current],
            )
            .map_err(database_error)?;
            Ok(json!({"version":1,"received":0}))
        }
        "part" => {
            let id = text(input, "id")?;
            let offset = integer(input, "offset")?;
            let data = payload(input)?;
            if data.is_empty() {
                return Err(invalid("empty part"));
            }
            let (version, state, received, _, _) = meta(db, store, owner, id)?;
            if state != "staged" {
                return Err(conflict("object is not accepting parts"));
            }
            let end = offset
                .checked_add(data.len() as i64)
                .ok_or_else(|| invalid("part offset overflow"))?;
            if end > store.max_bytes {
                return Err(invalid("object exceeds size limit"));
            }
            let stage = object_path(path, store, owner, id, version, true)?;
            if received > 0 && !stage.exists() {
                return Err(Failure::new(
                    503,
                    "recovery_pending",
                    "committed multipart bytes unavailable",
                ));
            }
            let mut file = OpenOptions::new()
                .read(true)
                .write(true)
                .create(true)
                .open(stage)
                .map_err(io)?;
            if file.metadata().map_err(io)?.len() < received as u64 {
                return Err(Failure::new(
                    503,
                    "recovery_pending",
                    "committed multipart bytes truncated",
                ));
            }
            if offset < received {
                if end > received {
                    return Err(conflict("overlapping part"));
                }
                let mut old = vec![0; data.len()];
                file.seek(SeekFrom::Start(offset as u64)).map_err(io)?;
                file.read_exact(&mut old).map_err(io)?;
                if old != data {
                    return Err(conflict("part retry content differs"));
                }
                return Ok(json!({"received":received}));
            }
            if offset != received {
                return Err(conflict("part offset gap"));
            }
            file.set_len(received as u64).map_err(io)?;
            file.seek(SeekFrom::Start(received as u64)).map_err(io)?;
            file.write_all(&data).map_err(io)?;
            file.sync_all().map_err(io)?;
            db.execute("UPDATE ral_internal_storage_object SET received=?4 WHERE store=?1 AND subject=?2 AND id=?3 AND version=?5 AND state='staged'",params![store.name,owner,id,end,version]).map_err(database_error)?;
            Ok(json!({"received":end}))
        }
        "finish" => {
            let id = text(input, "id")?;
            let (version, state, received, old_hash, _) = meta(db, store, owner, id)?;
            let expected = if input.get("sha256").is_some() {
                let checksum = text(input, "sha256")?;
                if checksum.len() != 64
                    || !checksum
                        .bytes()
                        .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
                {
                    return Err(invalid("sha256 must be 64 lowercase hex digits"));
                }
                Some(checksum)
            } else {
                None
            };
            if let (Some(expected), Some(actual)) = (expected, old_hash.as_deref()) {
                if expected != actual {
                    return Err(conflict("checksum mismatch"));
                }
            }
            if state == "ready" {
                return Ok(json!({"version":version,"size":received,"sha256":old_hash}));
            }
            if state == "publishing" {
                recover(
                    db,
                    path,
                    store,
                    owner,
                    id,
                    version,
                    &state,
                    received,
                    old_hash.as_deref(),
                )?;
                return Ok(json!({"version":version,"size":received,"sha256":old_hash}));
            }
            if state != "staged" {
                return Err(conflict("cannot finish deleted object"));
            }
            let stage = object_path(path, store, owner, id, version, true)?;
            let bytes = read_file(&stage, store.max_bytes as usize)?;
            if bytes.len() as i64 != received {
                return Err(conflict("multipart length differs from committed parts"));
            }
            let hash = digest(&bytes);
            if let Some(expected) = expected {
                if expected != hash {
                    return Err(conflict("checksum mismatch"));
                }
            }
            // Commit quota and publication intent before renaming. Recovery on the next
            // finish/read completes a durable intent; never report success for staged bytes.
            settle(db, store, owner, &format!("@object:{id}"), "consumed")?;
            db.execute(
                "UPDATE ral_internal_storage_quota SET used=used-?3 WHERE store=?1 AND subject=?2",
                params![store.name, owner, store.max_bytes - received],
            )
            .map_err(database_error)?;
            db.execute("UPDATE ral_internal_storage_object SET state='publishing',digest=?4 WHERE store=?1 AND subject=?2 AND id=?3",params![store.name,owner,id,hash]).map_err(database_error)?;
            Ok(json!({"state":"publishing","version":version,"size":received,"sha256":hash}))
        }
        "read" | "range" | "checksum" => {
            let id = text(input, "id")?;
            let (version, state, size, hash, _) = meta(db, store, owner, id)?;
            if state == "publishing" {
                recover(db, path, store, owner, id, version, &state, size, hash.as_deref())?;
            } else if state != "ready" {
                return Err(conflict("object not published"));
            }
            let bytes = read_file(
                &object_path(path, store, owner, id, version, false)?,
                store.max_bytes as usize,
            )?;
            if bytes.len() as i64 != size || hash.as_deref() != Some(digest(&bytes).as_str()) {
                return Err(Failure::new(503, "storage_corrupt", "object integrity check failed"));
            }
            if operation == "checksum" {
                return Ok(json!({"sha256":hash,"version":version,"size":size}));
            }
            let start = if operation == "range" {
                integer(input, "start")?
            } else {
                0
            };
            let end = if operation == "range" {
                integer(input, "end")?
            } else {
                size
            };
            if start > end || end > size {
                return Err(invalid("invalid byte range"));
            }
            Ok(
                json!({"hex":hex(&bytes[start as usize..end as usize]),"sha256":hash,"version":version,"size":size,"start":start,"end":end}),
            )
        }
        "replace" => {
            let id = text(input, "id")?;
            let expected = integer(input, "expected_version")?;
            let bytes = payload(input)?;
            replace_bytes(db, path, store, owner, id, expected, &bytes)
        }
        "link_issue" => {
            let id = text(input, "id")?;
            let (version, state, _, _, _) = meta(db, store, owner, id)?;
            if state != "ready" {
                return Err(conflict("cannot sign unpublished object"));
            }
            let lifetime = integer(input, "seconds")?;
            if lifetime == 0 || lifetime > 3600 {
                return Err(invalid("link lifetime must be 1..3600 seconds"));
            }
            let expiry = now()?
                .checked_add(lifetime)
                .ok_or_else(|| invalid("link expiry overflow"))?;
            let message = link_message(db, store, authorized.identity, id, version, current, expiry)?;
            let token = format!(
                "{owner}.{id}.{version}.{current}.{expiry}.{}",
                hex(&secrets::mac(link_secret(secret)?, message.as_bytes()))
            );
            Ok(json!({"method":"GET","url":format!("/_storage/{}/open/{token}",store.name),"expires_at":expiry}))
        }
        "link_open" => {
            let token = input
                .get("token")
                .and_then(Value::as_str)
                .filter(|v| !v.is_empty() && v.len() <= 256)
                .ok_or_else(|| invalid("invalid signed link"))?;
            let mut pieces = token.split('.');
            let parsed_owner = pieces.next().and_then(|s| s.parse::<i64>().ok());
            let id = pieces.next().unwrap_or("");
            let version = pieces.next().and_then(|s| s.parse::<i64>().ok());
            let gen = pieces.next().and_then(|s| s.parse::<i64>().ok());
            let expiry = pieces.next().and_then(|s| s.parse::<i64>().ok());
            let signature = pieces.next().unwrap_or("");
            let timestamp = now()?;
            if pieces.next().is_some()
                || parsed_owner != Some(owner)
                || version.is_none()
                || gen != Some(current)
                || expiry.is_none_or(|n| n <= timestamp)
                || signature.len() != 64
            {
                return Err(Failure::new(403, "invalid_link", "link is invalid, expired or revoked"));
            }
            let (stored_version, state, _, _, _) = meta(db, store, owner, id)?;
            if stored_version != version.unwrap() || state != "ready" {
                return Err(Failure::new(
                    403,
                    "invalid_link",
                    "object version is no longer available",
                ));
            }
            let message = link_message(
                db,
                store,
                authorized.identity,
                id,
                stored_version,
                current,
                expiry.unwrap(),
            )?;
            let tag = unhex(signature).map_err(|_| invalid("invalid signed link"))?;
            if !secrets::verify_mac(link_secret(secret)?, message.as_bytes(), &tag) {
                return Err(Failure::new(403, "invalid_link", "link signature invalid"));
            }
            handle(db, path, store, authorized, secret, "read", &json!({"id":id}))
        }
        "delete" | "abort" => {
            let id = text(input, "id")?;
            let (version, state, size, _, _) = meta(db, store, owner, id)?;
            if state == "deleted" {
                return Ok(json!({"deleted":true,"version":version}));
            }
            if operation == "abort" && state != "staged" {
                return Err(conflict("only staged upload can be aborted"));
            }
            if state == "publishing" {
                return Err(conflict("publication pending recovery; cannot delete"));
            }
            if state == "staged" {
                settle(db, store, owner, &format!("@object:{id}"), "returned")?;
            } else if state == "ready" {
                db.execute(
                    "UPDATE ral_internal_storage_quota SET used=used-?3 WHERE store=?1 AND subject=?2",
                    params![store.name, owner, size],
                )
                .map_err(database_error)?;
            }
            db.execute(
                "UPDATE ral_internal_storage_object SET state='deleted' WHERE store=?1 AND subject=?2 AND id=?3",
                params![store.name, owner, id],
            )
            .map_err(database_error)?;
            // A DB tombstone is the access boundary. Physical removal before the
            // transaction commits could destroy a still-ready object on rollback.
            // Orphan cleanup requires a separate recovery pass.
            Ok(json!({"deleted":true,"version":version}))
        }
        "list" => {
            let cursor = input.get("after").and_then(Value::as_str).unwrap_or("");
            if cursor.len() > 64 {
                return Err(invalid("invalid cursor"));
            }
            let count = integer(input, "limit")?;
            if count == 0 || count > 100 {
                return Err(invalid("list limit must be 1..100"));
            }
            let mut stmt=db.prepare("SELECT id,version,received FROM ral_internal_storage_object WHERE store=?1 AND subject=?2 AND id>?3 AND state='ready' ORDER BY id LIMIT ?4").map_err(database_error)?;
            let items = stmt
                .query_map(params![store.name, owner, cursor, count], |r| {
                    Ok(json!({"id":r.get::<_,String>(0)?,"version":r.get::<_,i64>(1)?,"size":r.get::<_,i64>(2)?}))
                })
                .map_err(database_error)?
                .collect::<Result<Vec<_>, _>>()
                .map_err(database_error)?;
            let next = items.last().and_then(|v| v.get("id")).and_then(Value::as_str);
            Ok(json!({"items":items,"after":next}))
        }
        _ => Err(Failure::new(404, "not_found", "unknown storage operation")),
    }
}

/// Replay committed publication intents before serving requests. A missing or
/// corrupt staged/final file fails startup rather than exposing a ready object.
/// Repeating after a crash between rename and DB commit is safe: both filenames
/// are canonical, and the stored digest/size are rechecked before marking ready.
pub(super) fn reconcile_pending(db: &Connection, path: &Path, stores: &[ObjectStore]) -> Result<(), Failure> {
    for store in stores {
        let mut stmt=db.prepare("SELECT subject,id,version,received,digest FROM ral_internal_storage_object WHERE store=?1 AND state='publishing'").map_err(database_error)?;
        let rows = stmt
            .query_map([store.name], |r| {
                Ok((
                    r.get::<_, i64>(0)?,
                    r.get::<_, String>(1)?,
                    r.get::<_, i64>(2)?,
                    r.get::<_, i64>(3)?,
                    r.get::<_, Option<String>>(4)?,
                ))
            })
            .map_err(database_error)?
            .collect::<Result<Vec<_>, _>>()
            .map_err(database_error)?;
        for (owner, id, version, size, hash) in rows {
            recover(
                db,
                path,
                store,
                owner,
                &id,
                version,
                "publishing",
                size,
                hash.as_deref(),
            )?;
        }
    }
    Ok(())
}

/// Readiness probes the declared filesystem adapter and pending publication
/// intents. This cannot establish atomicity across SQLite and filesystem.
pub(super) fn readiness(
    db: &Connection,
    path: &Path,
    stores: &[ObjectStore],
    scope: Option<&crate::scope::RequestScope>,
) -> Result<(), Failure> {
    static PROBE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    if stores.is_empty() {
        return Ok(());
    }
    fn probe(
        directory: &Path,
        sequence: &std::sync::atomic::AtomicU64,
        scope: Option<&crate::scope::RequestScope>,
    ) -> Result<(), Failure> {
        if let Some(scope) = scope {
            scope
                .check()
                .map_err(|_| Failure::new(503, "not_ready", "object readiness deadline or cancellation"))?;
        }
        match fs::create_dir(directory) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(_) => return Err(Failure::new(503, "not_ready", "object store directory unavailable")),
        }
        let metadata = fs::symlink_metadata(directory)
            .map_err(|_| Failure::new(503, "not_ready", "object store directory unavailable"))?;
        if !metadata.is_dir() || metadata.file_type().is_symlink() {
            return Err(Failure::new(503, "not_ready", "object store directory unavailable"));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if metadata.permissions().mode() & 0o077 != 0 {
                fs::set_permissions(directory, fs::Permissions::from_mode(0o700))
                    .map_err(|_| Failure::new(503, "not_ready", "object store permissions unavailable"))?;
            }
        }
        let probe = directory.join(format!(
            ".ral-ready-{}-{}",
            std::process::id(),
            sequence.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&probe)
            .map_err(|_| Failure::new(503, "not_ready", "object store directory not writable"))?;
        let written = file.write_all(b"ready");
        drop(file);
        let cleaned = fs::remove_file(probe);
        written.map_err(|_| Failure::new(503, "not_ready", "object store probe write failed"))?;
        cleaned.map_err(|_| Failure::new(503, "not_ready", "object store probe cleanup failed"))?;
        if let Some(scope) = scope {
            scope
                .check()
                .map_err(|_| Failure::new(503, "not_ready", "object readiness deadline or cancellation"))?;
        }
        Ok(())
    }
    let root = PathBuf::from(format!("{}.ral-objects", path.display()));
    probe(&root, &PROBE, scope)?;
    for store in stores {
        probe(&root.join(store.name), &PROBE, scope)?;
        let pending: bool = db
            .query_row(
                "SELECT EXISTS(SELECT 1 FROM ral_internal_storage_object WHERE store=?1 AND state='publishing')",
                [store.name],
                |row| row.get(0),
            )
            .map_err(database_error)?;
        if let Some(scope) = scope {
            scope
                .check()
                .map_err(|_| Failure::new(503, "not_ready", "object readiness deadline or cancellation"))?;
        }
        if pending {
            return Err(Failure::new(503, "not_ready", "object publication recovery pending"));
        }
    }
    Ok(())
}

/// Tombstones are committed before deleting bytes. A crashed cleanup is
/// repeatable on the next server startup; no live object path is removed.
pub(super) fn cleanup_deleted(db: &Connection, path: &Path, stores: &[ObjectStore]) -> Result<(), Failure> {
    for store in stores {
        let mut statement = db
            .prepare("SELECT subject,id FROM ral_internal_storage_object WHERE store=?1 AND state='deleted'")
            .map_err(database_error)?;
        let rows = statement
            .query_map([store.name], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, String>(1)?)))
            .map_err(database_error)?;
        for row in rows {
            let (owner, id) = row.map_err(database_error)?;
            let directory = object_path(path, store, owner, &id, 1, false)?
                .parent()
                .ok_or_else(|| Failure::internal("missing object directory"))?
                .to_owned();
            for entry in fs::read_dir(&directory).map_err(io)? {
                let entry = entry.map_err(io)?;
                let filename = entry.file_name();
                let Some(filename) = filename.to_str() else { continue };
                let Some(suffix) = filename.strip_prefix(&format!("{id}.")) else {
                    continue;
                };
                let Some((version, extension)) = suffix.split_once('.') else {
                    continue;
                };
                if version.parse::<i64>().is_err() || !matches!(extension, "data" | "stage") {
                    continue;
                }
                fs::remove_file(entry.path()).map_err(io)?;
            }
            File::open(directory).map_err(io)?.sync_all().map_err(io)?;
        }
    }
    Ok(())
}

/// Reconcile only files bearing this adapter's canonical id.version suffix.
/// The caller holds BEGIN IMMEDIATE so a newer version cannot race cleanup.
pub(super) fn cleanup_orphans(db: &Connection, path: &Path, stores: &[ObjectStore]) -> Result<(), Failure> {
    let root = PathBuf::from(format!("{}.ral-objects", path.display()));
    if !root.exists() {
        return Ok(());
    }
    for store in stores {
        let store_dir = root.join(store.name);
        if !store_dir.exists() {
            continue;
        }
        for owner_dir in fs::read_dir(store_dir).map_err(io)? {
            let owner_dir = owner_dir.map_err(io)?;
            if !owner_dir.file_type().map_err(io)?.is_dir() {
                continue;
            }
            let Some(owner) = owner_dir.file_name().to_str().and_then(|s| s.parse::<i64>().ok()) else {
                continue;
            };
            for entry in fs::read_dir(owner_dir.path()).map_err(io)? {
                let entry = entry.map_err(io)?;
                if !entry.file_type().map_err(io)?.is_file() {
                    continue;
                }
                let filename = entry.file_name();
                let Some(filename) = filename.to_str() else {
                    continue;
                };
                let mut parts = filename.split('.');
                let (Some(id), Some(version), Some(extension), None) =
                    (parts.next(), parts.next(), parts.next(), parts.next())
                else {
                    continue;
                };
                if id.is_empty()
                    || id.len() > 64
                    || !id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
                    || !matches!(extension, "stage" | "data")
                {
                    continue;
                }
                let Ok(version) = version.parse::<i64>() else {
                    continue;
                };
                if version <= 0 {
                    continue;
                }
                let current: Option<(i64, String)> = db
                    .query_row(
                        "SELECT version,state FROM ral_internal_storage_object WHERE store=?1 AND subject=?2 AND id=?3",
                        params![store.name, owner, id],
                        |r| Ok((r.get(0)?, r.get(1)?)),
                    )
                    .optional()
                    .map_err(database_error)?;
                let keep = match current {
                    Some((v, state)) if v == version => match state.as_str() {
                        "staged" => extension == "stage",
                        "publishing" => true,
                        "ready" => extension == "data",
                        _ => false,
                    },
                    _ => false,
                };
                if !keep {
                    fs::remove_file(entry.path()).map_err(io)?;
                }
            }
            File::open(owner_dir.path()).map_err(io)?.sync_all().map_err(io)?;
        }
    }
    Ok(())
}

pub(super) fn init(db: &Connection, stores: &[ObjectStore]) -> Result<(), Failure> {
    for store in stores {
        db.execute(
            "INSERT OR IGNORE INTO ral_internal_storage_clock VALUES (?1,0)",
            [store.name],
        )
        .map_err(database_error)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(1);
    /// Fixed 32-byte key for these tests only; never used outside `#[cfg(test)]`.
    const TEST_ONLY_STORAGE_KEY: &str = "01234567890123456789012345678901";
    const STORE: ObjectStore = ObjectStore {
        name: "Assets",
        max_bytes: 32,
        quota_bytes: 64,
        read_roles: &[0],
        write_roles: &[0],
    };
    fn setup() -> (Connection, PathBuf) {
        let db = Connection::open_in_memory().unwrap();
        for (_, ddl) in SCHEMAS {
            db.execute_batch(ddl).unwrap();
        }
        for (_, ddl) in security::schema() {
            db.execute_batch(&ddl).unwrap();
        }
        init(&db, &[STORE]).unwrap();
        let path = std::env::temp_dir().join(format!(
            "ral-storage-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let credential = path.with_extension("secret");
        fs::write(
            &credential,
            format!(r#"{{"secrets":[{{"name":"storage_link_key","value":"{TEST_ONLY_STORAGE_KEY}"}}]}}"#),
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&credential, fs::Permissions::from_mode(0o600)).unwrap();
        }
        (db, path)
    }
    fn operation(db: &Connection, path: &Path, name: &str, input: Value) -> Result<Value, Failure> {
        let keys = secrets::SecretStore::load(&path.with_extension("secret")).unwrap();
        db.execute_batch("BEGIN IMMEDIATE").unwrap();
        let result = identity(db, Principal::Subject(7), &STORE, name, &input).and_then(|authority| {
            handle(
                db,
                path,
                &STORE,
                authority,
                keys.lookup("storage_link_key"),
                name,
                &input,
            )
        });
        db.execute_batch(if result.is_ok() { "COMMIT" } else { "ROLLBACK" })
            .unwrap();
        result
    }
    #[test]
    fn quota_multipart_recovery_version_and_link_revocation() {
        let (db, path) = setup();
        let call = |name, input| operation(&db, &path, name, input).unwrap();
        assert_eq!(call("begin", json!({"id":"invoice"}))["version"], 1);
        assert_eq!(call("begin", json!({"id":"invoice"}))["received"], 0);
        assert_eq!(
            call("part", json!({"id":"invoice","offset":0,"hex":"6162"}))["received"],
            2
        );
        assert_eq!(
            call("part", json!({"id":"invoice","offset":0,"hex":"6162"}))["received"],
            2
        );
        assert_eq!(
            operation(&db, &path, "part", json!({"id":"invoice","offset":0,"hex":"ffff"}))
                .unwrap_err()
                .status,
            409
        );
        assert_eq!(call("finish", json!({"id":"invoice"}))["state"], "publishing");
        // A process dying here leaves DB intent and stage bytes: next read
        // verifies, renames and makes it visible without charging twice.
        assert_eq!(call("read", json!({"id":"invoice"}))["hex"], "6162");
        assert_eq!(call("quota", json!({}))["used"], 2);
        let link = call("link_issue", json!({"id":"invoice","seconds":30}));
        let url = link["url"].as_str().unwrap();
        let token = url.split('/').next_back().unwrap();
        assert_eq!(call("link_open", json!({"token":token}))["hex"], "6162");
        assert_eq!(
            call("replace", json!({"id":"invoice","expected_version":1,"hex":"616263"}))["version"],
            2
        );
        assert_eq!(
            operation(&db, &path, "link_open", json!({"token":token}))
                .unwrap_err()
                .status,
            403
        );
        assert_eq!(
            operation(
                &db,
                &path,
                "replace",
                json!({"id":"invoice","expected_version":1,"hex":"00"})
            )
            .unwrap_err()
            .status,
            409
        );
        assert_eq!(call("quota", json!({}))["used"], 3);
        let renewed = call("link_issue", json!({"id":"invoice","seconds":30}));
        let renewed_token = renewed["url"].as_str().unwrap().split('/').next_back().unwrap();
        assert_eq!(call("link_open", json!({"token":renewed_token}))["version"], 2);
        assert_eq!(call("cache_invalidate", json!({}))["generation"], 1);
        assert_eq!(
            operation(&db, &path, "link_open", json!({"token":renewed_token}))
                .unwrap_err()
                .status,
            403
        );
        db.execute_batch(evolution::HISTORY_SQL).unwrap();
        db.execute("INSERT INTO ral_internal_history VALUES (1, ?1)", ["aaaaaaaaaaaaaaaa"])
            .unwrap();
        let historical = call("link_issue", json!({"id":"invoice","seconds":30}));
        let historical_token = historical["url"].as_str().unwrap().split('/').next_back().unwrap();
        assert_eq!(call("link_open", json!({"token":historical_token}))["version"], 2);
        db.execute("UPDATE ral_internal_history SET generation=?1", ["bbbbbbbbbbbbbbbb"])
            .unwrap();
        assert_eq!(
            operation(&db, &path, "link_open", json!({"token":historical_token}))
                .unwrap_err()
                .status,
            403
        );
        call("delete", json!({"id":"invoice"}));
        assert_eq!(call("quota", json!({}))["used"], 0);
        assert_eq!(
            operation(&db, &path, "read", json!({"id":"invoice"}))
                .unwrap_err()
                .status,
            409
        );
        let _ = fs::remove_dir_all(format!("{}.ral-objects", path.display()));
        fs::remove_file(path.with_extension("secret")).unwrap();
    }
    #[test]
    fn generation_flight_and_keyed_quota_do_not_replay_effect() {
        let (db, path) = setup();
        let call = |name, input| operation(&db, &path, name, input).unwrap();
        assert_eq!(
            call("reserve", json!({"key":"upload-1","amount":5}))["state"],
            "reserved"
        );
        assert_eq!(
            call("reserve", json!({"key":"upload-1","amount":5}))["state"],
            "reserved"
        );
        assert_eq!(
            operation(&db, &path, "reserve", json!({"key":"upload-1","amount":6}))
                .unwrap_err()
                .status,
            409
        );
        assert_eq!(call("consume", json!({"key":"upload-1"}))["state"], "consumed");
        assert_eq!(call("consume", json!({"key":"upload-1"}))["state"], "consumed");
        assert_eq!(
            operation(&db, &path, "return", json!({"key":"upload-1"}))
                .unwrap_err()
                .status,
            409
        );
        assert_eq!(call("quota", json!({}))["used"], 5);
        let leader = call("flight_claim", json!({"key":"config","seconds":30}));
        assert_eq!(leader["leader"], true);
        assert_eq!(
            call("flight_claim", json!({"key":"config","seconds":30}))["leader"],
            false
        );
        assert_eq!(
            call(
                "cache_put",
                json!({"key":"config","value":"old","ttl":1,"stale":30,"generation":0,"flight_token":leader["token"]})
            )["generation"],
            0
        );
        assert_eq!(call("cache_get", json!({"key":"config"}))["value"], "old");
        assert_eq!(call("cache_invalidate", json!({}))["generation"], 1);
        assert_eq!(call("cache_get", json!({"key":"config"}))["state"], "miss");
        assert_eq!(
            operation(
                &db,
                &path,
                "cache_put",
                json!({"key":"config","value":"bad","ttl":1,"stale":0,"generation":0})
            )
            .unwrap_err()
            .status,
            409
        );
        let fetched = call("cache_fetch", json!({"key":"config","seconds":30}));
        assert_eq!(fetched["state"], "miss");
        assert_eq!(fetched["leader"], true);
        assert_eq!(
            call("cache_fetch", json!({"key":"config","seconds":30}))["leader"],
            false
        );
        assert_eq!(
            call(
                "cache_put",
                json!({"key":"config","value":"new","ttl":10,"stale":20,"generation":1,"flight_token":fetched["token"]})
            )["generation"],
            1
        );
        assert_eq!(
            call("cache_fetch", json!({"key":"config","seconds":30}))["state"],
            "fresh"
        );
        assert_eq!(
            call("rate", json!({"key":"request","limit":1,"seconds":30}))["allowed"],
            true
        );
        assert_eq!(
            operation(&db, &path, "rate", json!({"key":"request","limit":1,"seconds":30}))
                .unwrap_err()
                .status,
            429
        );
        fs::remove_file(path.with_extension("secret")).unwrap();
    }
    #[test]
    fn closed_storage_input_rejects_ambiguous_and_unknown_data() {
        assert!(decode("begin", br#"{"id":"safe","id":"other"}"#).is_err());
        assert!(decode("begin", br#"{"id":"safe","path":"../../other"}"#).is_err());
        assert!(decode("begin", br#"{"id":"safe"} {"id":"other"}"#).is_err());
        assert!(decode("begin", br#"{"id":["safe"]}"#).is_err());
        assert_eq!(decode("begin", br#"{"id":"safe"}"#).unwrap()["id"], "safe");
    }
}
