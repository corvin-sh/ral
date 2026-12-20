use super::*;
use rusqlite::params;
use serde::de::Error as _;
use serde::Deserializer as _;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

pub struct WorkEffect {
    pub table: usize,
    pub transition: usize,
    pub audited: bool,
}
pub struct Queue {
    pub name: &'static str,
    pub payload: Field,
    pub version: i64,
    pub max_attempts: i64,
    pub effect: WorkEffect,
}
pub struct Job {
    pub name: &'static str,
    pub checkpoint: Field,
    pub max_attempts: i64,
    pub period_ms: Option<i64>,
    pub effect: WorkEffect,
    pub compensation: Option<WorkEffect>,
}

const QUEUE_TABLE: &str = "ral_internal_queue";
const JOB_TABLE: &str = "ral_internal_jobs";
const QUEUE_SCHEMA: &str = "CREATE TABLE \"ral_internal_queue\" (\"name\" TEXT NOT NULL, \"id\" INTEGER NOT NULL CHECK (\"id\" >= 0), \"history\" TEXT NOT NULL CHECK (length(\"history\") <= 128), \"tenant\" INTEGER NOT NULL CHECK (\"tenant\" >= 0), \"subject\" INTEGER NOT NULL CHECK (\"subject\" >= 0), \"ordinal\" INTEGER NOT NULL CHECK (\"ordinal\" >= 0), \"ordering_key\" TEXT NOT NULL CHECK (length(CAST(\"ordering_key\" AS BLOB)) BETWEEN 1 AND 128), \"target_id\" INTEGER NOT NULL CHECK (\"target_id\" >= 0), \"payload\" INTEGER NOT NULL, \"version\" INTEGER NOT NULL, \"due_at_ms\" INTEGER NOT NULL, \"attempts\" INTEGER NOT NULL CHECK (\"attempts\" >= 0), \"token\" INTEGER NOT NULL CHECK (\"token\" >= 0), \"lease_until_ms\" INTEGER, \"state\" TEXT NOT NULL CHECK (\"state\" IN ('ready','leased','acked','dead')), \"output\" TEXT, PRIMARY KEY (\"name\", \"id\")) WITHOUT ROWID";
const JOB_SCHEMA: &str = "CREATE TABLE \"ral_internal_jobs\" (\"name\" TEXT NOT NULL, \"id\" INTEGER NOT NULL CHECK (\"id\" >= 0), \"history\" TEXT NOT NULL CHECK (length(\"history\") <= 128), \"tenant\" INTEGER NOT NULL CHECK (\"tenant\" >= 0), \"subject\" INTEGER NOT NULL CHECK (\"subject\" >= 0), \"target_id\" INTEGER NOT NULL CHECK (\"target_id\" >= 0), \"checkpoint\" INTEGER NOT NULL, \"origin_checkpoint\" INTEGER NOT NULL, \"due_at_ms\" INTEGER NOT NULL, \"origin_due_at_ms\" INTEGER NOT NULL, \"cycle\" INTEGER NOT NULL CHECK (\"cycle\" >= 0), \"attempts\" INTEGER NOT NULL CHECK (\"attempts\" >= 0), \"token\" INTEGER NOT NULL CHECK (\"token\" >= 0), \"lease_until_ms\" INTEGER, \"state\" TEXT NOT NULL CHECK (\"state\" IN ('ready','leased','cancel_requested','cancelled','done','dead','compensating','compensating_lease','compensated')), \"output\" TEXT, PRIMARY KEY (\"name\", \"id\")) WITHOUT ROWID";
const QUEUE_ORDER_INDEX: &str = "ral_internal_queue_order";
const QUEUE_ORDER_SQL: &str =
    "CREATE UNIQUE INDEX \"ral_internal_queue_order\" ON \"ral_internal_queue\" (\"name\", \"ordinal\")";

pub(super) fn extend_schema(schema: &mut Schema, queues: &[Queue], jobs: &[Job]) {
    if !queues.is_empty() {
        schema.definitions.push((QUEUE_TABLE.into(), QUEUE_SCHEMA.to_owned()));
        schema
            .definitions
            .push((QUEUE_ORDER_INDEX.into(), QUEUE_ORDER_SQL.to_owned()));
    }
    if !jobs.is_empty() {
        schema.definitions.push((JOB_TABLE.into(), JOB_SCHEMA.to_owned()));
    }
    if (!queues.is_empty() || !jobs.is_empty())
        && !schema.definitions.iter().any(|(name, _)| *name == super::INBOX_TABLE)
    {
        schema
            .definitions
            .push((super::INBOX_TABLE.into(), super::INBOX_SCHEMA.to_owned()));
    }
    if (queues.iter().any(|queue| queue.effect.audited)
        || jobs
            .iter()
            .any(|job| job.effect.audited || job.compensation.as_ref().is_some_and(|effect| effect.audited)))
        && !schema.definitions.iter().any(|(name, _)| *name == super::AUDIT_TABLE)
    {
        schema
            .definitions
            .push((super::AUDIT_TABLE.into(), super::AUDIT_SCHEMA.to_owned()));
    }
}
// Restoring a copied SQLite snapshot creates a different history, not a
// continuation of the old process's leases. Rebind only work owned by this
// schema, in the same transaction as the new generation and credential reset.
// Inbox receipts and outbox delivery bits remain exactly as copied: neither
// a committed effect nor an acknowledged source is repeated by restoration.
pub(super) fn rebind_restored_history(db: &Connection, schema: &Schema, generation: &str) -> Result<(), String> {
    if schema.definitions.iter().any(|(name, _)| name == QUEUE_TABLE) {
        let exhausted: bool = db
            .query_row(
                "SELECT EXISTS(SELECT 1 FROM ral_internal_queue WHERE state='leased' AND token=9223372036854775807)",
                [],
                |r| r.get(0),
            )
            .map_err(|e| e.to_string())?;
        if exhausted {
            return Err("restored queue claim token exhausted".into());
        }
        db.execute(
            "UPDATE ral_internal_queue SET history=?1, state=CASE WHEN state='leased' THEN 'ready' ELSE state END, token=CASE WHEN state='leased' THEN token+1 ELSE token END, lease_until_ms=NULL",
            [generation]).map_err(|e| e.to_string())?;
    }
    if schema.definitions.iter().any(|(name, _)| name == JOB_TABLE) {
        let exhausted: bool = db.query_row(
            "SELECT EXISTS(SELECT 1 FROM ral_internal_jobs WHERE state IN ('leased','cancel_requested','compensating_lease') AND token=9223372036854775807)",
            [], |r| r.get(0)).map_err(|e| e.to_string())?;
        if exhausted {
            return Err("restored job claim token exhausted".into());
        }
        db.execute(
            "UPDATE ral_internal_jobs SET history=?1, state=CASE state WHEN 'leased' THEN 'ready' WHEN 'cancel_requested' THEN 'cancelled' WHEN 'compensating_lease' THEN 'compensating' ELSE state END, token=CASE WHEN state IN ('leased','cancel_requested','compensating_lease') THEN token+1 ELSE token END, lease_until_ms=NULL",
            [generation]).map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn check_effect(tables: &[Table], effect: &WorkEffect, payload: &Field) -> Result<(), String> {
    let table = tables.get(effect.table).ok_or("work effect has unknown target table")?;
    if table.transitions.iter().any(|action| action.fence.is_some()) {
        return Err("work effect cannot bypass a fenced table".into());
    }
    let transition = table
        .transitions
        .get(effect.transition)
        .ok_or("work effect has unknown transition")?;
    if transition.keyed
        || transition.params.len() != 1
        || !same_kind(&transition.params[0].kind, &payload.kind)
        || !matches!(&transition.apply, Apply::Scalar(_))
    {
        return Err(
            "work effect requires an ordinary compiled scalar transition with matching single scalar parameter".into(),
        );
    }
    Ok(())
}
fn same_kind(left: &Kind, right: &Kind) -> bool {
    match (left, right) {
        (Kind::Int { min: a, max: b }, Kind::Int { min: c, max: d }) => a == c && b == d,
        (Kind::Bool, Kind::Bool) => true,
        (Kind::Enum(a), Kind::Enum(b)) => a == b,
        _ => false,
    }
}
pub(super) fn validate(tables: &[Table], queues: &[Queue], jobs: &[Job]) -> Result<(), String> {
    let mut names: HashSet<String> = tables.iter().map(|t| t.name.to_ascii_lowercase()).collect();
    for queue in queues {
        if !valid_identifier(queue.name)
            || queue.name.len() > 80
            || !names.insert(queue.name.to_ascii_lowercase())
            || queue.version <= 0
            || queue.max_attempts <= 0
        {
            return Err(format!("invalid queue descriptor: {}", queue.name));
        }
        check_effect(tables, &queue.effect, &queue.payload)?;
    }
    for job in jobs {
        if !valid_identifier(job.name)
            || job.name.len() > 80
            || !names.insert(job.name.to_ascii_lowercase())
            || job.max_attempts <= 0
            || job.period_ms.is_some_and(|p| p <= 0)
            || job.period_ms.is_some() && job.compensation.is_some()
        {
            return Err(format!("invalid job descriptor: {}", job.name));
        }
        check_effect(tables, &job.effect, &job.checkpoint)?;
        if let Some(effect) = &job.compensation {
            if effect.table != job.effect.table {
                return Err("compensation must target the same table".into());
            }
            check_effect(tables, effect, &job.checkpoint)?;
        }
    }
    Ok(())
}

// Strict envelope decoding: duplicate (including escaped duplicate) and extra
// fields are rejected before any operation is started.
struct WorkVisitor;
impl<'de> Visitor<'de> for WorkVisitor {
    type Value = Map<String, Value>;
    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("a work operation object")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let mut output = Map::new();
        while let Some((key, value)) = map.next_entry::<String, Value>()? {
            if output.insert(key, value).is_some() {
                return Err(A::Error::custom("duplicate work input field"));
            }
        }
        Ok(output)
    }
}
// We use the same visitor directly, rather than a Value intermediary which
// would erase repeated JSON keys.
fn input(body: &[u8], keys: &[&str]) -> Result<Map<String, Value>, Failure> {
    if body.len() > BODY_LIMIT {
        return Err(Failure::new(413, "body_too_large", "work input too large"));
    }
    let mut decoder = serde_json::Deserializer::from_slice(body);
    let object = decoder
        .deserialize_any(WorkVisitor)
        .map_err(|e| Failure::new(400, "invalid_input", e.to_string()))?;
    decoder
        .end()
        .map_err(|e| Failure::new(400, "invalid_input", e.to_string()))?;
    if object.len() != keys.len() || keys.iter().any(|key| !object.contains_key(*key)) {
        return Err(Failure::new(
            400,
            "invalid_input",
            "work operation has missing or extra fields",
        ));
    }
    Ok(object)
}
fn int(input: &Map<String, Value>, key: &str) -> Result<i64, Failure> {
    input[key]
        .as_i64()
        .ok_or_else(|| Failure::new(400, "invalid_input", format!("{key} must be an exact signed integer")))
}
fn nonnegative(input: &Map<String, Value>, key: &str) -> Result<i64, Failure> {
    let value = int(input, key)?;
    if value < 0 {
        Err(Failure::new(400, "invalid_input", format!("{key} must be nonnegative")))
    } else {
        Ok(value)
    }
}
fn text<'a>(input: &'a Map<String, Value>, key: &str) -> Result<&'a str, Failure> {
    input[key]
        .as_str()
        .ok_or_else(|| Failure::new(400, "invalid_input", format!("{key} must be text")))
}
fn payload(input: &Map<String, Value>, key: &str, descriptor: &Field) -> Result<i64, Failure> {
    let value = &input[key];
    let scalar = match &descriptor.kind {
        Kind::Int { min, max } => value.as_i64().filter(|n| n >= min && n <= max),
        Kind::Bool => value.as_bool().map(i64::from),
        Kind::Enum(cases) => value
            .as_str()
            .and_then(|name| cases.iter().position(|case| *case == name))
            .map(|index| index as i64),
        _ => None, // work effects still require a compiled scalar transition
    };
    scalar.ok_or_else(|| {
        Failure::new(
            400,
            "invalid_input",
            format!("wrong kind or out-of-domain value for {key}"),
        )
    })
}
fn history(db: &Connection) -> Result<String, Failure> {
    super::evolution::history_generation(db)
        .map(|value| value.unwrap_or_default())
        .map_err(|e| Failure::new(500, "history_mismatch", e))
}
fn expected_history(db: &Connection, input: &Map<String, Value>, stored: &str) -> Result<(), Failure> {
    let claimed = text(input, "history")?;
    if claimed != stored || stored != history(db)? {
        return Err(Failure::new(
            409,
            "stale_history",
            "worker claim belongs to a different durable history",
        ));
    }
    Ok(())
}
fn wall_now() -> Result<i64, Failure> {
    let ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|_| Failure::internal("system wall clock precedes UNIX epoch"))?
        .as_millis();
    i64::try_from(ms).map_err(|_| Failure::internal("wall clock exceeds persisted timestamp range"))
}
fn deadline(ms: i64, duration: i64) -> Result<i64, Failure> {
    if !(1..=86_400_000).contains(&duration) {
        return Err(Failure::new(
            400,
            "invalid_input",
            "lease_ms must be between 1 and 86400000",
        ));
    }
    ms.checked_add(duration)
        .ok_or_else(|| Failure::new(400, "invalid_input", "deadline overflow"))
}
fn now_after(start: Instant) -> Result<i64, Failure> {
    // Issue only the remaining portion of a monotonic duration. Persisted
    // absolute wall expiry is required for recovery after process restart.
    let elapsed =
        i64::try_from(start.elapsed().as_millis()).map_err(|_| Failure::internal("request duration overflow"))?;
    wall_now()?
        .checked_sub(elapsed)
        .ok_or_else(|| Failure::internal("deadline underflow"))
}
// Work ownership is durable producer provenance, not the bearer of an earlier
// claim. Every operation checks current authority again in its write attempt.
fn owner(db: &Connection, principal: Principal) -> Result<(i64, i64), Failure> {
    let identity = super::security::authorize_principal(db, principal)?;
    Ok((identity.tenant, identity.subject))
}
fn require_owner(actual: (i64, i64), tenant: i64, subject: i64) -> Result<(), Failure> {
    if actual != (tenant, subject) {
        return Err(Failure::new(403, "forbidden", "work belongs to another principal"));
    }
    Ok(())
}
fn target<'a>(
    tables: &'a [Table],
    schema: &Schema,
    effect: &WorkEffect,
    db: &Connection,
    id: i64,
    principal: Principal,
    action: &str,
) -> Result<(&'a Table, &'a Transition, Vec<i64>), Failure> {
    let table = &tables[effect.table];
    let row = read_row(db, table, &schema.statements[effect.table], id)?;
    if super::protected_table(table) {
        super::security::authorize_access(db, table, &row, principal, id, action)?;
    } else {
        // Work is never anonymous even when the target table has no policy.
        super::security::authorize_principal(db, principal)?;
    }
    Ok((table, &table.transitions[effect.transition], row))
}
fn apply_effect(
    tables: &[Table],
    schema: &Schema,
    effect: &WorkEffect,
    db: &Connection,
    id: i64,
    value: i64,
    principal: Principal,
) -> Result<Value, Failure> {
    let (table, transition, old) = target(tables, schema, effect, db, id, principal, "write")?;
    let new = transition_row(
        db,
        table,
        &schema.statements[effect.table],
        transition,
        id,
        &[value],
        &old,
    )?;
    if effect.audited {
        super::append_audit(db, table, id, transition.name, principal, Some(&old), &new, None)?;
    }
    Ok(row_json(table, id, &new))
}
fn work_identity(name: &str, id: i64, target: i64, value: i64, version: i64, history: &str) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(name.len() + history.len() + 48);
    bytes.extend_from_slice(&(name.len() as u64).to_be_bytes());
    bytes.extend_from_slice(name.as_bytes());
    for part in [id, target, value, version] {
        bytes.extend_from_slice(&part.to_be_bytes());
    }
    bytes.extend_from_slice(&(history.len() as u64).to_be_bytes());
    bytes.extend_from_slice(history.as_bytes());
    bytes
}
fn denied() -> Failure {
    Failure::new(
        409,
        "stale_claim",
        "claim expired, cancelled or superseded; effect not applied",
    )
}
fn json_output(output: Option<String>) -> Result<Value, Failure> {
    output
        .map(|s| serde_json::from_str(&s).map_err(|e| Failure::internal(format!("invalid persisted output: {e}"))))
        .transpose()
        .map(|value| value.unwrap_or(Value::Null))
}

pub(super) fn handle(
    connection: &mut Option<Connection>,
    schema: &Schema,
    tables: &[Table],
    queues: &[Queue],
    jobs: &[Job],
    method: &Method,
    path: &str,
    body: &[u8],
    principal: Principal,
    presented_generation: Option<&str>,
) -> Result<Option<(u16, Value)>, Failure> {
    let Some(rest) = path.strip_prefix("/_work/") else {
        return Ok(None);
    };
    let parts: Vec<&str> = rest.split('/').collect();
    if parts.len() != 2 {
        return Err(Failure::new(404, "not_found", "unknown work route"));
    }
    let [name, action] = [parts[0], parts[1]];
    if method != &Method::Post {
        return Err(Failure::new(404, "not_found", "unknown work method"));
    }
    if let Some(queue) = queues.iter().find(|q| q.name == name) {
        let result = transaction(connection, schema, true, |db| {
            super::security::authorize_principal(db, principal)?;
            super::evolution::require_generation(db, presented_generation)?;
            queue_action(db, schema, tables, queue, action, body, principal)
        })?;
        return Ok(Some((200, result)));
    }
    if let Some(job) = jobs.iter().find(|j| j.name == name) {
        let result = transaction(connection, schema, true, |db| {
            super::security::authorize_principal(db, principal)?;
            super::evolution::require_generation(db, presented_generation)?;
            job_action(db, schema, tables, job, action, body, principal)
        })?;
        return Ok(Some((200, result)));
    }
    Err(Failure::new(404, "not_found", "unknown work declaration"))
}
/// One bounded execution of a source-declared effect, not an interpreted job
/// body. Claim commits separately; a crash before finalize leaves it reclaimable.
/// The finalize operation owns the effect, inbox receipt, audit and terminal
/// work state in one transaction. Failure/unknown commit is surfaced, never
/// converted into an automatic retry of an effect.
pub(super) fn run_once(
    connection: &mut Option<Connection>,
    schema: &Schema,
    tables: &[Table],
    queues: &[Queue],
    jobs: &[Job],
    name: &str,
    principal: Principal,
    presented_generation: Option<&str>,
) -> Result<Value, Failure> {
    let is_queue = queues.iter().any(|queue| queue.name == name);
    if !is_queue && !jobs.iter().any(|job| job.name == name) {
        return Err(Failure::new(404, "not_found", "unknown declared work name"));
    }
    let claim_route = format!("/_work/{name}/claim");
    let claim = handle(
        connection,
        schema,
        tables,
        queues,
        jobs,
        &Method::Post,
        &claim_route,
        b"{\"lease_ms\":30000}",
        principal,
        presented_generation,
    )?
    .ok_or_else(|| Failure::internal("declared claim route not dispatched"))?
    .1;
    if claim.is_null() {
        return Ok(json!({"state":"idle"}));
    }
    let id = claim
        .get("id")
        .and_then(Value::as_i64)
        .ok_or_else(|| Failure::internal("claim missing id"))?;
    let token = claim
        .get("token")
        .and_then(Value::as_i64)
        .ok_or_else(|| Failure::internal("claim missing token"))?;
    let history = claim
        .get("history")
        .and_then(Value::as_str)
        .ok_or_else(|| Failure::internal("claim missing durable history"))?;
    let action = if is_queue {
        "ack"
    } else if claim.get("state").and_then(Value::as_str) == Some("compensating_lease") {
        "compensate"
    } else {
        "finish"
    };
    let route = format!("/_work/{name}/{action}");
    let request = serde_json::to_vec(&json!({"id":id,"token":token,"history":history}))
        .map_err(|error| Failure::internal(format!("cannot encode claimed work: {error}")))?;
    Ok(handle(
        connection,
        schema,
        tables,
        queues,
        jobs,
        &Method::Post,
        &route,
        &request,
        principal,
        presented_generation,
    )?
    .ok_or_else(|| Failure::internal("declared finalization route not dispatched"))?
    .1)
}

fn queue_action(
    db: &Connection,
    schema: &Schema,
    tables: &[Table],
    queue: &Queue,
    action: &str,
    body: &[u8],
    principal: Principal,
) -> Result<Value, Failure> {
    match action {
        "from_outbox" => {
            if !schema.definitions.iter().any(|(name, _)| *name == super::OUTBOX_TABLE) {
                return Err(Failure::new(
                    404,
                    "not_found",
                    "this program has no transactional outbox",
                ));
            }
            let data = input(body, &["event_id"])?;
            let event_id = text(&data, "event_id")?;
            if event_id.is_empty() || event_id.len() > 128 {
                return Err(Failure::new(
                    400,
                    "invalid_input",
                    "outbox event id must contain 1..128 UTF-8 bytes",
                ));
            }
            let payload = super::multi::read_outbox_authorized(db, tables, schema, event_id, principal)?;
            // Source and producer authority are checked before disclosing the
            // payload. Target admission, queue insertion and source delivery
            // then commit together under this caller's BEGIN IMMEDIATE.
            let published = queue_action(db, schema, tables, queue, "enqueue", payload.as_bytes(), principal)?;
            super::multi::mark_outbox_delivered(db, event_id)?;
            Ok(published)
        }
        "enqueue" => {
            let data = input(body, &["id", "key", "target_id", "payload", "version", "due_at_ms"])?;
            let id = nonnegative(&data, "id")?;
            let target_id = nonnegative(&data, "target_id")?;
            let version = int(&data, "version")?;
            if version != queue.version {
                return Err(Failure::new(
                    409,
                    "message_version",
                    "message version does not match declared queue",
                ));
            }
            let key = text(&data, "key")?;
            if !(1..=128).contains(&key.len()) {
                return Err(Failure::new(
                    400,
                    "invalid_input",
                    "ordering key must occupy 1..128 UTF-8 bytes",
                ));
            }
            let value = payload(&data, "payload", &queue.payload)?;
            let due = nonnegative(&data, "due_at_ms")?;
            let (tenant, subject) = owner(db, principal)?;
            target(tables, schema, &queue.effect, db, target_id, principal, "write")?;
            let generation = history(db)?;
            let existing: Option<(String, i64, i64, i64, i64, String, i64, i64)> = db.query_row(
                "SELECT ordering_key,target_id,payload,version,due_at_ms,history,tenant,subject FROM ral_internal_queue WHERE name=?1 AND id=?2",
                params![queue.name, id], |r| Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?,r.get(6)?,r.get(7)?)))
                .optional().map_err(database_error)?;
            if let Some(identity) = existing {
                require_owner((tenant, subject), identity.6, identity.7)?;
                if identity
                    != (
                        key.to_owned(),
                        target_id,
                        value,
                        version,
                        due,
                        generation.clone(),
                        tenant,
                        subject,
                    )
                {
                    return Err(Failure::new(
                        409,
                        "message_conflict",
                        "message id already denotes different immutable inputs or history",
                    ));
                }
                return Ok(json!({"id": id, "duplicate": true}));
            }
            // BEGIN IMMEDIATE serializes allocation. IDs are immutable identity,
            // not enqueue chronology: late inserts with smaller IDs cannot pass
            // an already leased head of the same ordering key.
            let last: Option<i64> = db
                .query_row(
                    "SELECT MAX(ordinal) FROM ral_internal_queue WHERE name=?1",
                    [queue.name],
                    |r| r.get(0),
                )
                .map_err(database_error)?;
            let ordinal = last
                .unwrap_or(-1)
                .checked_add(1)
                .ok_or_else(|| Failure::internal("queue ordinal exhausted"))?;
            db.execute("INSERT INTO ral_internal_queue (name,id,history,tenant,subject,ordinal,ordering_key,target_id,payload,version,due_at_ms,attempts,token,state) VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,?11,0,0,'ready')",
                params![queue.name,id,generation,tenant,subject,ordinal,key,target_id,value,version,due]).map_err(database_error)?;
            Ok(json!({"id": id, "duplicate": false}))
        }
        "claim" => {
            let data = input(body, &["lease_ms"])?;
            let lease_ms = int(&data, "lease_ms")?;
            let (tenant, subject) = owner(db, principal)?;
            let start = Instant::now();
            let now = wall_now()?;
            let until = deadline(now_after(start)?, lease_ms)?;
            for _ in 0..128 {
                let candidate: Option<(i64,i64,i64,i64,String,i64,i64,String)> = db.query_row(
                    "SELECT q.id,q.target_id,q.payload,q.version,q.ordering_key,q.attempts,q.token,q.history FROM ral_internal_queue q WHERE q.name=?1 AND q.tenant=?3 AND q.subject=?4 AND q.due_at_ms<=?2 AND (q.state='ready' OR (q.state='leased' AND q.lease_until_ms<=?2)) AND NOT EXISTS (SELECT 1 FROM ral_internal_queue earlier WHERE earlier.name=q.name AND earlier.tenant=q.tenant AND earlier.subject=q.subject AND earlier.ordering_key=q.ordering_key AND earlier.ordinal<q.ordinal AND earlier.state IN ('ready','leased')) ORDER BY q.due_at_ms,q.ordinal LIMIT 1",
                    params![queue.name,now,tenant,subject], |r| Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?,r.get(6)?,r.get(7)?)))
                    .optional().map_err(database_error)?;
                let Some((id, target_id, value, version, key, attempts, old_token, generation)) = candidate else {
                    return Ok(Value::Null);
                };
                target(tables, schema, &queue.effect, db, target_id, principal, "write")?;
                if generation != history(db)? {
                    return Err(Failure::new(
                        409,
                        "stale_history",
                        "message belongs to another durable history",
                    ));
                }
                if version != queue.version {
                    return Err(Failure::new(
                        409,
                        "message_version",
                        "stored message version does not match queue declaration",
                    ));
                }
                if attempts >= queue.max_attempts {
                    db.execute(
                        "UPDATE ral_internal_queue SET state='dead',lease_until_ms=NULL WHERE name=?1 AND id=?2",
                        params![queue.name, id],
                    )
                    .map_err(database_error)?;
                    continue;
                }
                let token = old_token
                    .checked_add(1)
                    .ok_or_else(|| Failure::internal("claim token exhausted"))?;
                let next_attempt = attempts
                    .checked_add(1)
                    .ok_or_else(|| Failure::internal("attempt counter overflow"))?;
                db.execute("UPDATE ral_internal_queue SET state='leased',attempts=?3,token=?4,lease_until_ms=?5 WHERE name=?1 AND id=?2",
                    params![queue.name,id,next_attempt,token,until]).map_err(database_error)?;
                return Ok(
                    json!({"id":id,"target_id":target_id,"key":key,"payload":typed(value,&queue.payload.kind)?,"version":version,"attempt":next_attempt,"token":token,"history":generation,"lease_until_ms":until}),
                );
            }
            // Commit bounded dead-letter cleanup; a later claim continues.
            Ok(Value::Null)
        }
        "status" => {
            let data = input(body, &["id"])?;
            let id = nonnegative(&data, "id")?;
            let requester = owner(db, principal)?;
            let row: Option<(i64,i64,String,i64,i64,Option<i64>,Option<String>,String,i64,i64)> = db.query_row(
                "SELECT target_id,version,state,attempts,token,lease_until_ms,output,history,tenant,subject FROM ral_internal_queue WHERE name=?1 AND id=?2",
                params![queue.name,id], |r| Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?,r.get(6)?,r.get(7)?,r.get(8)?,r.get(9)?)))
                .optional().map_err(database_error)?;
            let (target_id, version, state, attempts, token, lease_until_ms, output, generation, tenant, subject) =
                row.ok_or_else(|| Failure::new(404, "not_found", "message not found"))?;
            require_owner(requester, tenant, subject)?;
            target(tables, schema, &queue.effect, db, target_id, principal, "read")?;
            Ok(
                json!({"id":id,"version":version,"state":state,"attempts":attempts,"token":token,"history":generation,"lease_until_ms":lease_until_ms,"output":json_output(output)?}),
            )
        }
        "renew" | "nack" | "ack" => {
            let data = input(
                body,
                if action == "ack" {
                    &["id", "token", "history"][..]
                } else {
                    &["id", "token", "history", "delay_ms"][..]
                },
            )?;
            let id = nonnegative(&data, "id")?;
            let requester = owner(db, principal)?;
            let token = nonnegative(&data, "token")?;
            let now = wall_now()?;
            let row: Option<(i64,i64,i64,i64,String,Option<i64>,String,i64,i64)> = db.query_row(
                "SELECT target_id,payload,version,token,state,lease_until_ms,history,tenant,subject FROM ral_internal_queue WHERE name=?1 AND id=?2",
                params![queue.name,id], |r| Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?,r.get(6)?,r.get(7)?,r.get(8)?)))
                .optional().map_err(database_error)?;
            let (target_id, value, version, current, state, lease, generation, tenant, subject) =
                row.ok_or_else(denied)?;
            // Neither guessed IDs nor a borrowed lease grant another principal
            // access to this producer's message, including historical receipts.
            require_owner(requester, tenant, subject)?;
            target(tables, schema, &queue.effect, db, target_id, principal, "write")?;
            expected_history(db, &data, &generation)?;
            if state != "leased"
                || current != token
                || lease.is_none_or(|expiry| expiry <= now)
                || version != queue.version
            {
                return Err(denied());
            }
            if action == "renew" {
                let until = deadline(now_after(Instant::now())?, nonnegative(&data, "delay_ms")?)?
                    .max(lease.expect("checked live lease"));
                db.execute(
                    "UPDATE ral_internal_queue SET lease_until_ms=?3 WHERE name=?1 AND id=?2",
                    params![queue.name, id, until],
                )
                .map_err(database_error)?;
                return Ok(json!({"id":id,"token":token,"lease_until_ms":until}));
            }
            if action == "nack" {
                let delay = nonnegative(&data, "delay_ms")?;
                let due = now
                    .checked_add(delay)
                    .ok_or_else(|| Failure::new(400, "invalid_input", "delay overflow"))?;
                let attempts: i64 = db
                    .query_row(
                        "SELECT attempts FROM ral_internal_queue WHERE name=?1 AND id=?2",
                        params![queue.name, id],
                        |r| r.get(0),
                    )
                    .map_err(database_error)?;
                let state = if attempts >= queue.max_attempts {
                    "dead"
                } else {
                    "ready"
                };
                db.execute(
                    "UPDATE ral_internal_queue SET state=?3,due_at_ms=?4,lease_until_ms=NULL WHERE name=?1 AND id=?2",
                    params![queue.name, id, state, due],
                )
                .map_err(database_error)?;
                return Ok(json!({"id":id,"state":state,"due_at_ms":due}));
            }
            let event_id = format!("q/{}/{}", queue.name, id);
            let identity = work_identity(queue.name, id, target_id, value, version, &generation);
            let (output, _) = super::multi::inbox_effect_once(db, &event_id, &identity, |db| {
                apply_effect(tables, schema, &queue.effect, db, target_id, value, principal)
            })?;
            let serialized = serde_json::to_string(&output).map_err(|e| Failure::internal(e.to_string()))?;
            let changed = db.execute("UPDATE ral_internal_queue SET state='acked',lease_until_ms=NULL,output=?4 WHERE name=?1 AND id=?2 AND state='leased' AND token=?3 AND lease_until_ms>?5",
                params![queue.name,id,token,serialized,wall_now()?]).map_err(database_error)?;
            if changed != 1 {
                return Err(denied());
            }
            Ok(json!({"id":id,"state":"acked","output":output}))
        }
        _ => Err(Failure::new(404, "not_found", "unknown queue operation")),
    }
}
fn typed(value: i64, kind: &Kind) -> Result<Value, Failure> {
    match kind {
        Kind::Bool if (0..=1).contains(&value) => Ok(Value::Bool(value == 1)),
        Kind::Enum(cases) => cases
            .get(usize::try_from(value).map_err(|_| Failure::internal("invalid enum payload"))?)
            .map(|s| Value::String((*s).to_owned()))
            .ok_or_else(|| Failure::internal("invalid enum payload")),
        Kind::Int { min, max } if (*min..=*max).contains(&value) => Ok(json!(value)),
        _ => Err(Failure::internal("invalid stored work payload")),
    }
}

fn job_action(
    db: &Connection,
    schema: &Schema,
    tables: &[Table],
    job: &Job,
    action: &str,
    body: &[u8],
    principal: Principal,
) -> Result<Value, Failure> {
    match action {
        "schedule" => {
            let data = input(body, &["id", "target_id", "checkpoint", "due_at_ms"])?;
            let id = nonnegative(&data, "id")?;
            let target_id = nonnegative(&data, "target_id")?;
            let checkpoint = payload(&data, "checkpoint", &job.checkpoint)?;
            let due = nonnegative(&data, "due_at_ms")?;
            let (tenant, subject) = owner(db, principal)?;
            target(tables, schema, &job.effect, db, target_id, principal, "write")?;
            let generation = history(db)?;
            let existing: Option<(i64,i64,i64,String,i64,i64)> = db.query_row("SELECT target_id,origin_checkpoint,origin_due_at_ms,history,tenant,subject FROM ral_internal_jobs WHERE name=?1 AND id=?2",
                params![job.name,id],|r|Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?))).optional().map_err(database_error)?;
            if let Some(existing) = existing {
                require_owner((tenant, subject), existing.4, existing.5)?;
                if existing != (target_id, checkpoint, due, generation.clone(), tenant, subject) {
                    return Err(Failure::new(
                        409,
                        "job_conflict",
                        "job id already denotes different immutable schedule or history",
                    ));
                }
                return Ok(json!({"id":id,"duplicate":true}));
            }
            db.execute("INSERT INTO ral_internal_jobs (name,id,history,tenant,subject,target_id,checkpoint,origin_checkpoint,due_at_ms,origin_due_at_ms,cycle,attempts,token,state) VALUES (?1,?2,?3,?4,?5,?6,?7,?7,?8,?8,0,0,0,'ready')",
                params![job.name,id,generation,tenant,subject,target_id,checkpoint,due]).map_err(database_error)?;
            Ok(json!({"id":id,"duplicate":false}))
        }
        "claim" => {
            let data = input(body, &["lease_ms"])?;
            let (tenant, subject) = owner(db, principal)?;
            let start = Instant::now();
            let now = wall_now()?;
            let until = deadline(now_after(start)?, int(&data, "lease_ms")?)?;
            for _ in 0..128 {
                let candidate:Option<(i64,i64,i64,i64,i64,String,String)> = db.query_row(
                    "SELECT id,target_id,checkpoint,attempts,token,state,history FROM ral_internal_jobs WHERE name=?1 AND tenant=?3 AND subject=?4 AND (due_at_ms<=?2 OR (state='cancel_requested' AND lease_until_ms<=?2)) AND (state='ready' OR state='compensating' OR (state IN ('leased','cancel_requested','compensating_lease') AND lease_until_ms<=?2)) ORDER BY due_at_ms,id LIMIT 1",
                    params![job.name,now,tenant,subject],|r|Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?,r.get(6)?))).optional().map_err(database_error)?;
                let Some((id, target_id, checkpoint, attempts, old_token, state, generation)) = candidate else {
                    return Ok(Value::Null);
                };
                target(tables, schema, &job.effect, db, target_id, principal, "write")?;
                if generation != history(db)? {
                    return Err(Failure::new(
                        409,
                        "stale_history",
                        "job belongs to another durable history",
                    ));
                }
                if state == "cancel_requested" || attempts >= job.max_attempts {
                    let next = if state == "cancel_requested" {
                        "cancelled"
                    } else {
                        "dead"
                    };
                    db.execute(
                        "UPDATE ral_internal_jobs SET state=?3,lease_until_ms=NULL WHERE name=?1 AND id=?2",
                        params![job.name, id, next],
                    )
                    .map_err(database_error)?;
                    continue;
                }
                let token = old_token
                    .checked_add(1)
                    .ok_or_else(|| Failure::internal("job token exhausted"))?;
                let next_attempt = attempts
                    .checked_add(1)
                    .ok_or_else(|| Failure::internal("job attempts exhausted"))?;
                let next_state = if state.starts_with("compensating") {
                    "compensating_lease"
                } else {
                    "leased"
                };
                db.execute("UPDATE ral_internal_jobs SET state=?3,attempts=?4,token=?5,lease_until_ms=?6 WHERE name=?1 AND id=?2",
                    params![job.name,id,next_state,next_attempt,token,until]).map_err(database_error)?;
                return Ok(
                    json!({"id":id,"target_id":target_id,"checkpoint":typed(checkpoint,&job.checkpoint.kind)?,"token":token,"attempt":next_attempt,"state":next_state,"history":generation,"lease_until_ms":until}),
                );
            }
            // Commit bounded cancellation/dead-letter cleanup.
            Ok(Value::Null)
        }
        "status" | "cancel" | "request_compensation" => {
            let data = input(body, &["id"])?;
            let id = nonnegative(&data, "id")?;
            let requester = owner(db, principal)?;
            let row:Option<(i64,String,i64,i64,i64,Option<i64>,Option<String>,String,i64,i64)> = db.query_row(
                "SELECT target_id,state,cycle,attempts,token,lease_until_ms,output,history,tenant,subject FROM ral_internal_jobs WHERE name=?1 AND id=?2",
                params![job.name,id],|r|Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?,r.get(6)?,r.get(7)?,r.get(8)?,r.get(9)?)))
                .optional().map_err(database_error)?;
            let (target_id, mut state, cycle, attempts, token, lease, output, generation, tenant, subject) =
                row.ok_or_else(|| Failure::new(404, "not_found", "job not found"))?;
            require_owner(requester, tenant, subject)?;
            target(
                tables,
                schema,
                &job.effect,
                db,
                target_id,
                principal,
                if action == "status" { "read" } else { "write" },
            )?;
            if action != "status" && generation != history(db)? {
                return Err(Failure::new(
                    409,
                    "stale_history",
                    "job belongs to another durable history",
                ));
            }
            if action == "cancel" {
                state = match state.as_str() {
                    "ready" => "cancelled",
                    "leased" => "cancel_requested",
                    "cancel_requested" => "cancel_requested",
                    _ => return Err(Failure::new(409, "invalid_state", "cannot cancel this job state")),
                }
                .to_owned();
                db.execute(
                    "UPDATE ral_internal_jobs SET state=?3 WHERE name=?1 AND id=?2",
                    params![job.name, id, state],
                )
                .map_err(database_error)?;
            } else if action == "request_compensation" {
                if job.compensation.is_none() || state != "done" {
                    return Err(Failure::new(
                        409,
                        "invalid_state",
                        "only a completed job with declared compensation can be compensated",
                    ));
                }
                state = "compensating".to_owned();
                db.execute(
                    "UPDATE ral_internal_jobs SET state='compensating',attempts=0,due_at_ms=?3 WHERE name=?1 AND id=?2",
                    params![job.name, id, wall_now()?],
                )
                .map_err(database_error)?;
            }
            Ok(
                json!({"id":id,"state":state,"cycle":cycle,"attempts":attempts,"token":token,"history":generation,"lease_until_ms":lease,"output":json_output(output)?}),
            )
        }
        "heartbeat" | "checkpoint" | "finish" | "stop" | "compensate" => {
            let keys: &[&str] = if action == "heartbeat" {
                &["id", "token", "history", "lease_ms"]
            } else if action == "checkpoint" {
                &["id", "token", "history", "checkpoint"]
            } else {
                &["id", "token", "history"]
            };
            let data = input(body, keys)?;
            let id = nonnegative(&data, "id")?;
            let token = nonnegative(&data, "token")?;
            let requester = owner(db, principal)?;
            let row:Option<(i64,i64,i64,i64,String,Option<i64>,i64,String,i64,i64)> = db.query_row("SELECT target_id,checkpoint,cycle,token,state,lease_until_ms,due_at_ms,history,tenant,subject FROM ral_internal_jobs WHERE name=?1 AND id=?2",
                params![job.name,id],|r|Ok((r.get(0)?,r.get(1)?,r.get(2)?,r.get(3)?,r.get(4)?,r.get(5)?,r.get(6)?,r.get(7)?,r.get(8)?,r.get(9)?))).optional().map_err(database_error)?;
            let (target_id, checkpoint, cycle, current, state, lease, due, generation, tenant, subject) =
                row.ok_or_else(denied)?;
            require_owner(requester, tenant, subject)?;
            target(tables, schema, &job.effect, db, target_id, principal, "write")?;
            expected_history(db, &data, &generation)?;
            let now = wall_now()?;
            if current != token
                || lease.is_none_or(|expiry| expiry <= now)
                || !matches!(state.as_str(), "leased" | "cancel_requested" | "compensating_lease")
            {
                return Err(denied());
            }
            if action == "heartbeat" {
                if state == "cancel_requested" {
                    return Err(Failure::new(
                        409,
                        "invalid_state",
                        "cancelled job cannot renew its lease",
                    ));
                }
                let until = deadline(now_after(Instant::now())?, int(&data, "lease_ms")?)?
                    .max(lease.expect("checked live lease"));
                db.execute(
                    "UPDATE ral_internal_jobs SET lease_until_ms=?3 WHERE name=?1 AND id=?2",
                    params![job.name, id, until],
                )
                .map_err(database_error)?;
                return Ok(json!({"id":id,"token":token,"lease_until_ms":until}));
            }
            if action == "checkpoint" {
                if state != "leased" {
                    return Err(Failure::new(
                        409,
                        "invalid_state",
                        "cancelled or compensating job cannot advance checkpoint",
                    ));
                }
                let value = payload(&data, "checkpoint", &job.checkpoint)?;
                db.execute(
                    "UPDATE ral_internal_jobs SET checkpoint=?3 WHERE name=?1 AND id=?2",
                    params![job.name, id, value],
                )
                .map_err(database_error)?;
                return Ok(json!({"id":id,"token":token,"checkpoint":typed(value,&job.checkpoint.kind)?}));
            }
            if action == "stop" {
                if state != "cancel_requested" {
                    return Err(Failure::new(409, "invalid_state", "job cancellation not requested"));
                }
                db.execute(
                    "UPDATE ral_internal_jobs SET state='cancelled',lease_until_ms=NULL WHERE name=?1 AND id=?2",
                    params![job.name, id],
                )
                .map_err(database_error)?;
                return Ok(json!({"id":id,"state":"cancelled"}));
            }
            let compensation = action == "compensate";
            if compensation && state != "compensating_lease"
                || !compensation && (action != "finish" || state != "leased")
            {
                return Err(Failure::new(409, "invalid_state", "job cannot finalize in this state"));
            }
            let effect = if compensation {
                job.compensation
                    .as_ref()
                    .ok_or_else(|| Failure::new(409, "invalid_state", "compensation is not declared"))?
            } else {
                &job.effect
            };
            let event_id = format!("{}/{}/{}/{}", if compensation { "c" } else { "j" }, job.name, id, cycle);
            let identity = work_identity(job.name, id, target_id, checkpoint, cycle, &generation);
            let (output, _) = super::multi::inbox_effect_once(db, &event_id, &identity, |db| {
                apply_effect(tables, schema, effect, db, target_id, checkpoint, principal)
            })?;
            let serialized = serde_json::to_string(&output).map_err(|e| Failure::internal(e.to_string()))?;
            let (next_state, next_due, next_cycle) = if compensation {
                ("compensated", due, cycle)
            } else if let Some(period) = job.period_ms {
                let next = due
                    .checked_add(period)
                    .ok_or_else(|| Failure::internal("periodic schedule overflow"))?;
                let next_cycle = cycle
                    .checked_add(1)
                    .ok_or_else(|| Failure::internal("periodic cycle overflow"))?;
                ("ready", next, next_cycle)
            } else {
                ("done", due, cycle)
            };
            let changed=db.execute("UPDATE ral_internal_jobs SET state=?4,due_at_ms=?5,cycle=?6,attempts=0,lease_until_ms=NULL,output=?7,checkpoint=CASE WHEN ?9 THEN origin_checkpoint ELSE checkpoint END WHERE name=?1 AND id=?2 AND token=?3 AND lease_until_ms>?8",params![job.name,id,token,next_state,next_due,next_cycle,serialized,wall_now()?,job.period_ms.is_some()]).map_err(database_error)?;
            if changed != 1 {
                return Err(denied());
            }
            Ok(json!({"id":id,"state":next_state,"cycle":next_cycle,"output":output}))
        }
        _ => Err(Failure::new(404, "not_found", "unknown job operation")),
    }
}
