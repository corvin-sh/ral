//! Closed transactional identity state. Bearer material is stored only as SHA-256 digests.
//! SQLite, the system clock and ring's system RNG are trusted implementation components.
use super::{database_error, protected_table, read_row, Failure, Principal, Schema, Table};
use ring::{
    digest,
    rand::{SecureRandom, SystemRandom},
};
use rusqlite::{params, Connection, OptionalExtension};
use serde::Deserialize;
use serde_json::{json, Value};
use std::time::{SystemTime, UNIX_EPOCH};

pub(super) const SESSIONS_TABLE: &str = "ral_internal_sessions";
pub(super) const REVOCATIONS_TABLE: &str = "ral_internal_revocations";
pub(super) const CHALLENGES_TABLE: &str = "ral_internal_challenges";
pub(super) const CAPABILITIES_TABLE: &str = "ral_internal_capabilities";
pub(super) const CREDENTIALS_TABLE: &str = "ral_internal_credentials";

pub(super) fn schema() -> Vec<(&'static str, String)> {
    [
        (SESSIONS_TABLE, "CREATE TABLE \"ral_internal_sessions\" (\"digest\" BLOB PRIMARY KEY, \"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"role\" INTEGER NOT NULL, \"expires\" INTEGER NOT NULL, \"epoch\" INTEGER NOT NULL, \"revoked\" INTEGER NOT NULL DEFAULT 0, \"issuer\" BLOB) WITHOUT ROWID"),
        (REVOCATIONS_TABLE, "CREATE TABLE \"ral_internal_revocations\" (\"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"epoch\" INTEGER NOT NULL DEFAULT 0, \"disabled\" INTEGER NOT NULL DEFAULT 0, PRIMARY KEY (\"subject\", \"tenant\")) WITHOUT ROWID"),
        (CHALLENGES_TABLE, "CREATE TABLE \"ral_internal_challenges\" (\"digest\" BLOB PRIMARY KEY, \"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"expires\" INTEGER NOT NULL, \"epoch\" INTEGER NOT NULL) WITHOUT ROWID"),
        (CAPABILITIES_TABLE, "CREATE TABLE \"ral_internal_capabilities\" (\"digest\" BLOB PRIMARY KEY, \"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"role\" INTEGER NOT NULL, \"resource\" TEXT NOT NULL, \"row_id\" INTEGER NOT NULL, \"action\" TEXT NOT NULL, \"expires\" INTEGER NOT NULL, \"epoch\" INTEGER NOT NULL, \"parent\" BLOB, \"issuer\" BLOB, \"revoked\" INTEGER NOT NULL DEFAULT 0) WITHOUT ROWID"),
        (CREDENTIALS_TABLE, "CREATE TABLE \"ral_internal_credentials\" (\"digest\" BLOB PRIMARY KEY, \"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"role\" INTEGER NOT NULL, \"expires\" INTEGER NOT NULL, \"revoked\" INTEGER NOT NULL DEFAULT 0) WITHOUT ROWID"),
    ].into_iter().map(|(name, sql)| (name, sql.to_owned())).collect()
}

pub(super) fn now() -> Result<i64, Failure> {
    i64::try_from(
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|_| Failure::internal("system clock before epoch"))?
            .as_secs(),
    )
    .map_err(|_| Failure::internal("system clock out of range"))
}

pub(super) fn hash(bytes: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(digest::digest(&digest::SHA256, bytes).as_ref());
    out
}

fn token(prefix: &str) -> Result<(String, [u8; 32]), Failure> {
    let mut raw = [0u8; 32];
    SystemRandom::new()
        .fill(&mut raw)
        .map_err(|_| Failure::internal("secure randomness unavailable"))?;
    use base64::Engine;
    let text = format!(
        "{prefix}{}",
        base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(raw)
    );
    Ok((text.clone(), hash(text.as_bytes())))
}

fn denied() -> Failure {
    Failure::new(401, "unauthorized", "valid unexpired credential required")
}
fn forbidden() -> Failure {
    Failure::new(403, "forbidden", "operation not authorized")
}

#[derive(Clone, Copy)]
pub(super) struct Identity {
    pub subject: i64,
    pub tenant: i64,
    pub role: i64,
    pub epoch: i64,
    pub expires: i64,
    pub bearer: Option<[u8; 32]>,
    pub capability: Option<[u8; 32]>,
}

fn epoch(db: &Connection, subject: i64, tenant: i64) -> Result<i64, Failure> {
    let state: Option<(i64, i64)> = db
        .query_row(
            "SELECT epoch, disabled FROM ral_internal_revocations WHERE subject = ?1 AND tenant = ?2",
            params![subject, tenant],
            |row| Ok((row.get(0)?, row.get(1)?)),
        )
        .optional()
        .map_err(database_error)?;
    match state {
        Some((_, 1)) => Err(denied()),
        Some((value, 0)) => Ok(value),
        None => Ok(0),
        _ => Err(Failure::internal("invalid revocation state")),
    }
}

fn credential(db: &Connection, digest: &[u8; 32], time: i64) -> Result<Option<Identity>, Failure> {
    let row: Option<(i64, i64, i64, i64, i64)> = db
        .query_row(
            "SELECT subject, tenant, role, expires, revoked FROM ral_internal_credentials WHERE digest = ?1",
            [digest.as_slice()],
            |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?)),
        )
        .optional()
        .map_err(database_error)?;
    let Some((subject, tenant, role, expires, revoked)) = row else {
        return Ok(None);
    };
    if revoked != 0 || expires <= time {
        return Err(denied());
    }
    let current_epoch = epoch(db, subject, tenant)?;
    Ok(Some(Identity {
        subject,
        tenant,
        role,
        epoch: current_epoch,
        expires,
        bearer: Some(*digest),
        capability: None,
    }))
}

pub(super) fn authorize_principal(db: &Connection, principal: Principal) -> Result<Identity, Failure> {
    let time = now()?;
    match principal {
        Principal::Anonymous => Err(denied()),
        // Legacy test-only and operator-provisioned owner profile; no session claims.
        Principal::Subject(subject) => Ok(Identity {
            subject,
            tenant: 0,
            role: 0,
            epoch: epoch(db, subject, 0)?,
            expires: i64::MAX,
            bearer: None,
            capability: None,
        }),
        Principal::Scoped {
            subject,
            tenant,
            role,
            expires,
            digest,
        } => {
            if expires.is_some_and(|end| end <= time) {
                return Err(denied());
            }
            if db
                .query_row(
                    "SELECT revoked FROM ral_internal_credentials WHERE digest = ?1",
                    [digest.as_slice()],
                    |r| r.get::<_, i64>(0),
                )
                .optional()
                .map_err(database_error)?
                .is_some_and(|value| value != 0)
            {
                return Err(denied());
            }
            Ok(Identity {
                subject,
                tenant,
                role,
                epoch: epoch(db, subject, tenant)?,
                expires: expires.unwrap_or(i64::MAX),
                bearer: Some(digest),
                capability: None,
            })
        }
        Principal::Session(digest) => {
            if let Some(identity) = credential(db, &digest, time)? {
                return Ok(identity);
            }
            let row: Option<(i64,i64,i64,i64,i64,i64,Option<Vec<u8>>)> = db.query_row(
                "SELECT subject, tenant, role, expires, epoch, revoked, issuer FROM ral_internal_sessions WHERE digest = ?1", [digest.as_slice()],
                |r| Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?,r.get(6)?)))
                .optional().map_err(database_error)?;
            let (subject, tenant, role, expires, saved_epoch, revoked, issuer) = row.ok_or_else(denied)?;
            if revoked != 0 || expires <= time || saved_epoch != epoch(db, subject, tenant)? {
                return Err(denied());
            }
            if let Some(issuer) = issuer {
                let revoked: Option<i64> = db
                    .query_row(
                        "SELECT revoked FROM ral_internal_credentials WHERE digest = ?1",
                        [issuer],
                        |r| r.get(0),
                    )
                    .optional()
                    .map_err(database_error)?;
                if revoked.is_some_and(|value| value != 0) {
                    return Err(denied());
                }
            }
            Ok(Identity {
                subject,
                tenant,
                role,
                epoch: saved_epoch,
                expires,
                bearer: Some(digest),
                capability: None,
            })
        }
        Principal::Capability(digest) => {
            let row: Option<(i64, i64, i64, i64, i64, i64)> = db
                .query_row(
                    "SELECT subject,tenant,role,expires,epoch,revoked FROM ral_internal_capabilities WHERE digest=?1",
                    [digest.as_slice()],
                    |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?, r.get(5)?)),
                )
                .optional()
                .map_err(database_error)?;
            let (subject, tenant, role, expires, saved_epoch, revoked) = row.ok_or_else(denied)?;
            if revoked != 0 || expires <= time || saved_epoch != epoch(db, subject, tenant)? {
                return Err(denied());
            }
            let mut parent: Option<Vec<u8>> = Some(digest.to_vec());
            // Every ancestor's issuer and epoch remain live; revoking the root
            // issuer cannot be bypassed by delegating through a child.
            for _ in 0..16 {
                let Some(current) = parent else { break };
                let entry: (Option<Vec<u8>>,i64,Option<Vec<u8>>,i64,i64,i64,i64,i64) = db.query_row(
                    "SELECT parent,revoked,issuer,expires,subject,tenant,role,epoch FROM ral_internal_capabilities WHERE digest=?1",
                    [current], |r| Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?,r.get(6)?,r.get(7)?)))
                    .map_err(database_error)?;
                if entry.1 != 0
                    || entry.3 <= time
                    || entry.4 != subject
                    || entry.5 != tenant
                    || entry.6 != role
                    || entry.7 != saved_epoch
                {
                    return Err(denied());
                }
                if let Some(issuer) = entry.2 {
                    let revoked: i64 = db.query_row(
                        "SELECT EXISTS(SELECT 1 FROM ral_internal_sessions WHERE digest=?1 AND revoked<>0) OR EXISTS(SELECT 1 FROM ral_internal_credentials WHERE digest=?1 AND revoked<>0)",
                        [issuer], |r| r.get(0)).map_err(database_error)?;
                    if revoked != 0 {
                        return Err(denied());
                    }
                }
                parent = entry.0;
            }
            if parent.is_some() {
                return Err(denied());
            }
            Ok(Identity {
                subject,
                tenant,
                role,
                epoch: saved_epoch,
                expires,
                bearer: None,
                capability: Some(digest),
            })
        }
    }
}

fn scope(db: &Connection, digest: &[u8; 32], table: &str, id: i64, action: &str) -> Result<(), Failure> {
    let allowed: bool = db
        .query_row(
            "SELECT resource,row_id,action FROM ral_internal_capabilities WHERE digest=?1",
            [digest.as_slice()],
            |r| Ok((r.get::<_, String>(0)?, r.get::<_, i64>(1)?, r.get::<_, String>(2)?)),
        )
        .map_err(database_error)
        .map(|(resource, row_id, permitted)| {
            resource == table && row_id == id && (permitted == action || permitted == "write" && action == "read")
        })?;
    if allowed {
        Ok(())
    } else {
        Err(forbidden())
    }
}

fn ensure_delegation_depth(db: &Connection, mut parent: Option<[u8; 32]>) -> Result<(), Failure> {
    // The newly issued child counts toward the 16-link validation bound.
    for _ in 0..15 {
        let Some(digest) = parent else {
            return Ok(());
        };
        let ancestor: Option<Vec<u8>> = db
            .query_row(
                "SELECT parent FROM ral_internal_capabilities WHERE digest=?1",
                [digest.as_slice()],
                |row| row.get(0),
            )
            .map_err(database_error)?;
        parent = match ancestor {
            Some(raw) => Some(
                raw.as_slice()
                    .try_into()
                    .map_err(|_| Failure::internal("invalid capability ancestry"))?,
            ),
            None => None,
        };
    }
    if parent.is_some() {
        Err(forbidden())
    } else {
        Ok(())
    }
}

pub(super) fn authorize_access(
    db: &Connection,
    table: &Table,
    values: &[i64],
    principal: Principal,
    id: i64,
    action: &str,
) -> Result<Identity, Failure> {
    if !protected_table(table) {
        return Err(forbidden());
    }
    let identity = authorize_principal(db, principal)?;
    if table.owner.is_some_and(|i| values[i] != identity.subject)
        || table.tenant.is_some_and(|i| values[i] != identity.tenant)
    {
        return Err(forbidden());
    }
    if !table.policies.is_empty()
        && !table.policies.iter().any(|policy| {
            policy.action == action
                && policy.role == identity.role
                && policy.attribute.is_none_or(|(field, value)| values[field] == value)
        })
    {
        return Err(forbidden());
    }
    if let Some(digest) = identity.capability {
        scope(db, &digest, table.name, id, action)?;
    }
    Ok(identity)
}
/// A named external effect is granted only by a compiler-emitted nonempty
/// role allowlist for this declaration. The resource is a trusted literal
/// (e.g. `client/Payments`), never a request-selected hostname or key.
pub(super) fn authorize_named_resource(
    db: &Connection,
    principal: Principal,
    resource: &str,
    action: &str,
    allowed_roles: &[i64],
) -> Result<Identity, Failure> {
    let identity = authorize_principal(db, principal)?;
    if allowed_roles.is_empty() || !allowed_roles.contains(&identity.role) {
        return Err(forbidden());
    }
    if let Some(digest) = identity.capability {
        scope(db, &digest, resource, 0, action)?;
    }
    Ok(identity)
}

/// Called only from a route matched against a source-declared resource.
pub(super) fn delegate_named(
    db: &Connection,
    principal: Principal,
    resource: &str,
    action: &str,
    allowed_roles: &[i64],
    seconds: i64,
) -> Result<Value, Failure> {
    if !(1..=3600).contains(&seconds) {
        return Err(forbidden());
    }
    let identity = authorize_named_resource(db, principal, resource, action, allowed_roles)?;
    ensure_delegation_depth(db, identity.capability)?;
    let expires = now()?
        .checked_add(seconds)
        .ok_or_else(|| Failure::internal("clock out of range"))?
        .min(identity.expires);
    let (value, digest) = token("cap_")?;
    db.execute("INSERT INTO ral_internal_capabilities (digest,subject,tenant,role,resource,row_id,action,expires,epoch,parent,issuer) VALUES (?1,?2,?3,?4,?5,0,?6,?7,?8,?9,?10)",
        params![digest.as_slice(),identity.subject,identity.tenant,identity.role,resource,action,expires,identity.epoch,identity.capability.as_ref().map(|v|v.as_slice()),identity.bearer.as_ref().map(|v|v.as_slice())]).map_err(database_error)?;
    Ok(json!({"capability":value,"expires":expires}))
}

pub(super) fn create_session(db: &Connection, principal: Principal) -> Result<Value, Failure> {
    if matches!(principal, Principal::Capability(_)) {
        return Err(forbidden());
    }
    if let Principal::Session(digest) = principal {
        if credential(db, &digest, now()?)?.is_none() {
            return Err(forbidden());
        }
    }
    let identity = authorize_principal(db, principal)?;
    let expires = now()?
        .checked_add(3600)
        .ok_or_else(|| Failure::internal("clock out of range"))?
        .min(identity.expires);
    if expires <= now()? {
        return Err(denied());
    }
    let (bearer, digest) = token("ral_")?;
    db.execute("INSERT INTO ral_internal_sessions (digest,subject,tenant,role,expires,epoch,issuer) VALUES (?1,?2,?3,?4,?5,?6,?7)",
        params![digest.as_slice(),identity.subject,identity.tenant,identity.role,expires,identity.epoch,identity.bearer.as_ref().map(|v| v.as_slice())]).map_err(database_error)?;
    Ok(json!({"session":bearer,"expires":expires}))
}

pub(super) fn end_session(db: &Connection, principal: Principal) -> Result<Value, Failure> {
    let Principal::Session(digest) = principal else {
        return Err(forbidden());
    };
    authorize_principal(db, principal)?;
    if db
        .execute(
            "UPDATE ral_internal_sessions SET revoked=1 WHERE digest=?1",
            [digest.as_slice()],
        )
        .map_err(database_error)?
        != 1
    {
        return Err(forbidden());
    }
    Ok(json!({"ended":true}))
}

pub(super) fn revoke_all(db: &Connection, principal: Principal) -> Result<Value, Failure> {
    if matches!(principal, Principal::Capability(_)) {
        return Err(forbidden());
    }
    let identity = authorize_principal(db, principal)?;
    let next_epoch = identity
        .epoch
        .checked_add(1)
        .ok_or_else(|| Failure::internal("revocation generation exhausted"))?;
    db.execute("INSERT INTO ral_internal_revocations (subject,tenant,epoch) VALUES (?1,?2,?3) ON CONFLICT(subject,tenant) DO UPDATE SET epoch=?3",
        params![identity.subject,identity.tenant,next_epoch]).map_err(database_error)?;
    Ok(json!({"revoked":true}))
}

pub(super) fn challenge(db: &Connection, principal: Principal) -> Result<Value, Failure> {
    if matches!(principal, Principal::Capability(_)) {
        return Err(forbidden());
    }
    let identity = authorize_principal(db, principal)?;
    let expires = now()?
        .checked_add(300)
        .ok_or_else(|| Failure::internal("clock out of range"))?
        .min(identity.expires);
    let (value, digest) = token("chal_")?;
    db.execute(
        "INSERT INTO ral_internal_challenges (digest,subject,tenant,expires,epoch) VALUES (?1,?2,?3,?4,?5)",
        params![
            digest.as_slice(),
            identity.subject,
            identity.tenant,
            expires,
            identity.epoch
        ],
    )
    .map_err(database_error)?;
    Ok(json!({"challenge":value,"expires":expires}))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ChallengeBody {
    challenge: String,
}
pub(super) fn consume_challenge(db: &Connection, principal: Principal, body: &[u8]) -> Result<Value, Failure> {
    if matches!(principal, Principal::Capability(_)) {
        return Err(forbidden());
    }
    let identity = authorize_principal(db, principal)?;
    let input: ChallengeBody =
        serde_json::from_slice(body).map_err(|_| Failure::new(400, "invalid_input", "invalid challenge body"))?;
    if !input.challenge.starts_with("chal_") || input.challenge.len() != 48 {
        return Err(forbidden());
    }
    let changed = db.execute("DELETE FROM ral_internal_challenges WHERE digest=?1 AND subject=?2 AND tenant=?3 AND epoch=?4 AND expires>?5",
        params![hash(input.challenge.as_bytes()).as_slice(),identity.subject,identity.tenant,identity.epoch,now()?]).map_err(database_error)?;
    if changed != 1 {
        return Err(forbidden());
    }
    Ok(json!({"consumed":true}))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DelegateBody {
    resource: String,
    row_id: i64,
    action: String,
    seconds: i64,
}
pub(super) fn delegate(
    db: &Connection,
    tables: &[Table],
    schema: &Schema,
    principal: Principal,
    body: &[u8],
) -> Result<Value, Failure> {
    let identity = authorize_principal(db, principal)?;
    let input: DelegateBody =
        serde_json::from_slice(body).map_err(|_| Failure::new(400, "invalid_input", "invalid delegation body"))?;
    if input.resource.is_empty()
        || input.row_id < 0
        || !matches!(input.action.as_str(), "read" | "write")
        || !(1..=3600).contains(&input.seconds)
    {
        return Err(Failure::new(400, "invalid_input", "invalid delegation scope"));
    }
    let target = tables
        .iter()
        .position(|table| table.name == input.resource)
        .ok_or_else(forbidden)?;
    let table = &tables[target];
    if !protected_table(table) {
        return Err(forbidden());
    }
    let row = read_row(db, table, &schema.statements[target], input.row_id)?;
    authorize_access(db, table, &row, principal, input.row_id, &input.action)?;
    let expires = now()?
        .checked_add(input.seconds)
        .ok_or_else(|| Failure::internal("clock out of range"))?
        .min(identity.expires);
    ensure_delegation_depth(db, identity.capability)?;
    let (value, digest) = token("cap_")?;
    db.execute("INSERT INTO ral_internal_capabilities (digest,subject,tenant,role,resource,row_id,action,expires,epoch,parent,issuer) VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,?11)",
        params![digest.as_slice(),identity.subject,identity.tenant,identity.role,input.resource,input.row_id,input.action,expires,identity.epoch,identity.capability.as_ref().map(|v|v.as_slice()),identity.bearer.as_ref().map(|v|v.as_slice())]).map_err(database_error)?;
    Ok(json!({"capability":value,"expires":expires}))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RevokeBody {
    capability: String,
}
pub(super) fn revoke_capability(db: &Connection, principal: Principal, body: &[u8]) -> Result<Value, Failure> {
    let identity = authorize_principal(db, principal)?;
    let input: RevokeBody =
        serde_json::from_slice(body).map_err(|_| Failure::new(400, "invalid_input", "invalid revocation body"))?;
    if !input.capability.starts_with("cap_") || input.capability.len() != 47 {
        return Err(forbidden());
    }
    let digest = hash(input.capability.as_bytes());
    let owned: Option<(i64, i64)> = db
        .query_row(
            "SELECT subject,tenant FROM ral_internal_capabilities WHERE digest=?1",
            [digest.as_slice()],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()
        .map_err(database_error)?;
    if owned != Some((identity.subject, identity.tenant)) {
        return Err(forbidden());
    }
    if let Some(parent) = identity.capability {
        // A delegated capability may revoke only itself or its direct children.
        let child: Option<Vec<u8>> = db
            .query_row(
                "SELECT parent FROM ral_internal_capabilities WHERE digest=?1",
                [digest.as_slice()],
                |r| r.get(0),
            )
            .optional()
            .map_err(database_error)?
            .flatten();
        if digest != parent && child.as_deref() != Some(parent.as_slice()) {
            return Err(forbidden());
        }
    }
    db.execute(
        "UPDATE ral_internal_capabilities SET revoked=1 WHERE digest=?1",
        [digest.as_slice()],
    )
    .map_err(database_error)?;
    Ok(json!({"revoked":true}))
}

pub(super) fn rotate_credential(db: &Connection, principal: Principal) -> Result<Value, Failure> {
    // Only operator-provisioned scoped or previously rotated credentials may rotate;
    // a session or capability cannot create a new credential.
    let issuer = match principal {
        Principal::Scoped { digest, .. } => digest,
        Principal::Session(digest) if credential(db, &digest, now()?)?.is_some() => digest,
        _ => return Err(forbidden()),
    };
    let identity = authorize_principal(db, principal)?;
    let expiry = now()?
        .checked_add(86400)
        .ok_or_else(|| Failure::internal("clock out of range"))?
        .min(identity.expires);
    let changed = db.execute(
        "INSERT INTO ral_internal_credentials (digest,subject,tenant,role,expires,revoked) VALUES (?1,?2,?3,?4,?5,1) ON CONFLICT(digest) DO UPDATE SET revoked=1 WHERE revoked=0",
        params![issuer.as_slice(),identity.subject,identity.tenant,identity.role,identity.expires]).map_err(database_error)?;
    if changed != 1 {
        return Err(denied());
    }
    let (bearer, digest) = token("ral_")?;
    db.execute(
        "INSERT INTO ral_internal_credentials (digest,subject,tenant,role,expires) VALUES (?1,?2,?3,?4,?5)",
        params![
            digest.as_slice(),
            identity.subject,
            identity.tenant,
            identity.role,
            expiry
        ],
    )
    .map_err(database_error)?;
    Ok(json!({"credential":bearer,"expires":expiry}))
}

pub(super) fn invalidate_after_restore(db: &Connection) -> Result<(), Failure> {
    let exhausted: bool = db
        .query_row(
            "SELECT EXISTS(SELECT 1 FROM ral_internal_revocations WHERE epoch >= 9223372036854775807 OR epoch < 0)",
            [],
            |row| row.get(0),
        )
        .map_err(database_error)?;
    if exhausted {
        return Err(Failure::internal("revocation generation exhausted"));
    }
    db.execute_batch("DELETE FROM ral_internal_sessions; DELETE FROM ral_internal_challenges; DELETE FROM ral_internal_capabilities; DELETE FROM ral_internal_credentials; UPDATE ral_internal_revocations SET epoch=epoch+1;").map_err(database_error)
}
