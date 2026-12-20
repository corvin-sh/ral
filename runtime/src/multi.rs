//! A closed multi-row SQLite attempt. All row reads, authorization, guards,
//! writes and receipts run under the caller's BEGIN IMMEDIATE transaction.
use super::*;
use rusqlite::params;

pub(super) fn validate(tables: &[Table], transitions: &[MultiTransition]) -> Result<(), String> {
    let mut names = HashSet::new();
    for transition in transitions {
        if !valid_identifier(transition.name) || !names.insert(transition.name) || transition.rows.len() < 2 {
            return Err(format!("invalid or duplicate transaction: {}", transition.name));
        }
        validate_fields(transition.params, false)?;
        if transition
            .params
            .iter()
            .any(|field| !matches!(&field.kind, Kind::Int { .. } | Kind::Bool | Kind::Enum(_)))
        {
            return Err(format!("transaction {} requires scalar argument ABI", transition.name));
        }
        let mut participants = HashSet::new();
        for row in transition.rows {
            if !valid_identifier(row.name) || !participants.insert(row.name) || tables.get(row.table).is_none() {
                return Err(format!("invalid transaction participant: {}", row.name));
            }
            if typed_table(&tables[row.table]) {
                return Err(format!(
                    "multi-row transaction {} requires scalar participant ABI",
                    transition.name
                ));
            }
            if tables[row.table]
                .transitions
                .iter()
                .any(|action| action.fence.is_some())
            {
                return Err(format!(
                    "multi-row transaction {} cannot bypass fenced table {}",
                    transition.name, tables[row.table].name
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn multi_key_exists(db: &Connection, key: &str) -> Result<bool, Failure> {
    db.query_row(
        "SELECT EXISTS(SELECT 1 FROM ral_internal_multi_operations WHERE key = ?1)",
        [key],
        |row| row.get(0),
    )
    .map_err(database_error)
}

fn valid_event_id(value: &str) -> bool {
    !value.is_empty() && value.len() <= 128
}

#[derive(Clone)]
struct Event {
    id: String,
    payload: String,
}

struct EventSeed;
impl<'de> DeserializeSeed<'de> for EventSeed {
    type Value = Event;
    fn deserialize<D: serde::Deserializer<'de>>(self, d: D) -> Result<Event, D::Error> {
        d.deserialize_map(self)
    }
}
impl<'de> Visitor<'de> for EventSeed {
    type Value = Event;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("an outbox event with id and payload")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Event, A::Error> {
        let (mut id, mut payload) = (None, None);
        while let Some(name) = map.next_key::<String>()? {
            match name.as_str() {
                "id" if id.is_none() => id = Some(map.next_value::<String>()?),
                "payload" if payload.is_none() => payload = Some(map.next_value::<String>()?),
                "id" | "payload" => return Err(A::Error::custom(format!("duplicate field: {name}"))),
                _ => return Err(A::Error::custom(format!("unknown event field: {name}"))),
            }
        }
        let id = id.ok_or_else(|| A::Error::custom("missing event id"))?;
        if !valid_event_id(&id) {
            return Err(A::Error::custom("event id must contain 1 to 128 UTF-8 bytes"));
        }
        Ok(Event {
            id,
            payload: payload.ok_or_else(|| A::Error::custom("missing event payload"))?,
        })
    }
}

struct RowsSeed<'a>(&'a [RowBinding]);
impl<'de> DeserializeSeed<'de> for RowsSeed<'_> {
    type Value = Vec<i64>;
    fn deserialize<D: serde::Deserializer<'de>>(self, d: D) -> Result<Vec<i64>, D::Error> {
        d.deserialize_map(self)
    }
}
impl<'de> Visitor<'de> for RowsSeed<'_> {
    type Value = Vec<i64>;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a map of participant names to nonnegative row IDs")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Vec<i64>, A::Error> {
        let mut ids = vec![None; self.0.len()];
        while let Some(name) = map.next_key::<String>()? {
            let index = self
                .0
                .iter()
                .position(|row| row.name == name)
                .ok_or_else(|| A::Error::custom(format!("unknown participant: {name}")))?;
            if ids[index].is_some() {
                return Err(A::Error::custom(format!("duplicate participant: {name}")));
            }
            let value = map.next_value::<Value>()?;
            ids[index] = Some(
                value
                    .as_i64()
                    .filter(|value| *value >= 0)
                    .ok_or_else(|| A::Error::custom(format!("invalid row ID: {name}")))?,
            );
        }
        ids.into_iter()
            .enumerate()
            .map(|(index, id)| {
                id.ok_or_else(|| A::Error::custom(format!("missing participant: {}", self.0[index].name)))
            })
            .collect()
    }
}

struct RequestSeed<'a>(&'a MultiTransition);
struct InputRequest {
    key: Option<String>,
    ids: Vec<i64>,
    args: Vec<i64>,
    outbox: Option<Event>,
    inbox: Option<String>,
}
impl<'de> DeserializeSeed<'de> for RequestSeed<'_> {
    type Value = InputRequest;
    fn deserialize<D: serde::Deserializer<'de>>(self, d: D) -> Result<InputRequest, D::Error> {
        d.deserialize_map(self)
    }
}
impl<'de> Visitor<'de> for RequestSeed<'_> {
    type Value = InputRequest;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a transaction request with rows, args and optional key/event")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<InputRequest, A::Error> {
        let (mut key, mut ids, mut args, mut outbox, mut inbox) = (None, None, None, None, None);
        while let Some(name) = map.next_key::<String>()? {
            match name.as_str() {
                "key" if key.is_none() && self.0.keyed => {
                    let value = map.next_value::<String>()?;
                    if !valid_event_id(&value) {
                        return Err(A::Error::custom("key must contain 1 to 128 UTF-8 bytes"));
                    }
                    key = Some(value);
                }
                "rows" if ids.is_none() => ids = Some(map.next_value_seed(RowsSeed(self.0.rows))?),
                "args" if args.is_none() => args = Some(map.next_value_seed(Input(self.0.params))?),
                "outbox" if outbox.is_none() => outbox = Some(map.next_value_seed(EventSeed)?),
                "inbox" if inbox.is_none() => {
                    let value = map.next_value::<String>()?;
                    if !valid_event_id(&value) {
                        return Err(A::Error::custom("inbox id must contain 1 to 128 UTF-8 bytes"));
                    }
                    inbox = Some(value);
                }
                "key" | "rows" | "args" | "outbox" | "inbox" => {
                    return Err(A::Error::custom(format!("duplicate or forbidden field: {name}")))
                }
                _ => return Err(A::Error::custom(format!("unknown field: {name}"))),
            }
        }
        if self.0.keyed && key.is_none() {
            return Err(A::Error::custom("missing key"));
        }
        Ok(InputRequest {
            key,
            ids: ids.ok_or_else(|| A::Error::custom("missing rows"))?,
            args: args.ok_or_else(|| A::Error::custom("missing args"))?,
            outbox,
            inbox,
        })
    }
}
fn decode_request(bytes: &[u8], operation: &MultiTransition) -> Result<InputRequest, Failure> {
    if bytes.len() > BODY_LIMIT {
        return Err(Failure::new(413, "body_too_large", "request body exceeds 65536 bytes"));
    }
    let mut decoder = serde_json::Deserializer::from_slice(bytes);
    let request = RequestSeed(operation)
        .deserialize(&mut decoder)
        .map_err(|error| Failure::new(400, "invalid_input", error.to_string()))?;
    decoder
        .end()
        .map_err(|error| Failure::new(400, "invalid_input", error.to_string()))?;
    Ok(request)
}

fn row_ids_bytes(ids: &[i64]) -> Vec<u8> {
    encode_params(ids)
}
fn identity_bytes(operation: &MultiTransition, request: &InputRequest) -> Vec<u8> {
    let mut identity = Vec::new();
    let add = |buf: &mut Vec<u8>, bytes: &[u8]| {
        buf.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
        buf.extend_from_slice(bytes);
    };
    add(&mut identity, operation.name.as_bytes());
    for (row, id) in operation.rows.iter().zip(&request.ids) {
        add(&mut identity, row.name.as_bytes());
        add(&mut identity, &(row.table as u64).to_be_bytes());
        add(&mut identity, &id.to_be_bytes());
    }
    add(&mut identity, &encode_params(&request.args));
    if let Some(key) = &request.key {
        identity.push(1);
        add(&mut identity, key.as_bytes());
    } else {
        identity.push(0);
    }
    if let Some(event) = &request.inbox {
        identity.push(1);
        add(&mut identity, event.as_bytes());
    } else {
        identity.push(0);
    }
    if let Some(event) = &request.outbox {
        identity.push(1);
        add(&mut identity, event.id.as_bytes());
        add(&mut identity, event.payload.as_bytes());
    } else {
        identity.push(0);
    }
    identity
}

/// The caller owns BEGIN IMMEDIATE. A replay returns the historical result,
/// never reruns `effect`; conflicts fail before any new receipt is written.
pub(crate) fn inbox_effect_once(
    db: &Connection,
    event_id: &str,
    identity: &[u8],
    effect: impl FnOnce(&Connection) -> Result<Value, Failure>,
) -> Result<(Value, bool), Failure> {
    if !valid_event_id(event_id) {
        return Err(Failure::new(400, "invalid_input", "invalid inbox event ID"));
    }
    let stored: Option<(Vec<u8>, String)> = db
        .query_row(
            "SELECT identity, output FROM ral_internal_inbox WHERE event_id = ?1",
            [event_id],
            |row| Ok((row.get(0)?, row.get(1)?)),
        )
        .optional()
        .map_err(database_error)?;
    if let Some((previous, output)) = stored {
        if previous != identity {
            return Err(Failure::new(
                409,
                "event_conflict",
                "inbox event has different identity",
            ));
        }
        let value = serde_json::from_str(&output)
            .map_err(|error| Failure::internal(format!("invalid inbox receipt: {error}")))?;
        return Ok((value, false));
    }
    let value = effect(db)?;
    let output = serde_json::to_string(&value).map_err(|error| Failure::internal(error.to_string()))?;
    db.execute(
        "INSERT INTO ral_internal_inbox (event_id, identity, output) VALUES (?1, ?2, ?3)",
        params![event_id, identity, output],
    )
    .map_err(database_error)?;
    Ok((value, true))
}

/// Savepoints only nest within a caller-owned attempt; a failed rollback is
/// never treated as a confirmed abort or a retry authorization.
#[allow(dead_code)] // kept for nested attempts; no generated program uses it yet
pub(crate) fn savepoint<T>(
    db: &Connection,
    operation: impl FnOnce(&Connection) -> Result<T, Failure>,
) -> Result<T, Failure> {
    db.execute_batch("SAVEPOINT ral_attempt").map_err(database_error)?;
    match operation(db) {
        Ok(value) => {
            db.execute_batch("RELEASE SAVEPOINT ral_attempt")
                .map_err(database_error)?;
            Ok(value)
        }
        Err(error) => {
            db.execute_batch("ROLLBACK TO SAVEPOINT ral_attempt; RELEASE SAVEPOINT ral_attempt")
                .map_err(|failure| {
                    Failure::new(500, "outcome_unknown", format!("savepoint rollback failed: {failure}"))
                })?;
            Err(error)
        }
    }
}

pub(crate) fn append_outbox(
    db: &Connection,
    event_id: &str,
    payload: &str,
    tables: &[Table],
    operation: &MultiTransition,
    ids: &[i64],
    principal: Principal,
) -> Result<(), Failure> {
    if !valid_event_id(event_id) {
        return Err(Failure::new(400, "invalid_input", "invalid outbox event ID"));
    }
    let protected = operation.rows.iter().any(|row| protected_table(&tables[row.table]));
    let producer = if protected || !matches!(principal, Principal::Anonymous) {
        let identity = security::authorize_principal(db, principal)?;
        (identity.subject, identity.tenant)
    } else {
        (-1, -1)
    };
    let sources: Vec<_> = operation
        .rows
        .iter()
        .zip(ids)
        .map(|(row, id)| (tables[row.table].name, *id))
        .collect();
    let source_rows = serde_json::to_string(&sources).map_err(|e| Failure::internal(e.to_string()))?;
    db.execute("INSERT INTO ral_internal_outbox (event_id, payload, delivered, producer_subject, producer_tenant, source_rows) VALUES (?1, ?2, 0, ?3, ?4, ?5)",
        params![event_id, payload, producer.0, producer.1, source_rows])
        .map_err(|error| match error {
            rusqlite::Error::SqliteFailure(details, _) if details.code == rusqlite::ErrorCode::ConstraintViolation =>
                Failure::new(409, "event_conflict", "outbox event already exists"),
            error => database_error(error),
        })?;
    Ok(())
}

/// Return event data only to its original producer while that identity retains
/// write authority over every source participant. Caller holds BEGIN IMMEDIATE
/// and commits delivery/enqueue in the same SQLite attempt.
pub(crate) fn read_outbox_authorized(
    db: &Connection,
    tables: &[Table],
    schema: &Schema,
    event_id: &str,
    principal: Principal,
) -> Result<String, Failure> {
    if !valid_event_id(event_id) {
        return Err(Failure::new(400, "invalid_input", "invalid outbox event ID"));
    }
    // Validate live identity before even looking up a receipt. Read only the
    // immutable admission metadata, then current sources, then event payload.
    let identity = if matches!(principal, Principal::Anonymous) {
        None
    } else {
        Some(security::authorize_principal(db, principal)?)
    };
    let record: Option<(i64, i64, String)> = db
        .query_row(
            "SELECT producer_subject, producer_tenant, source_rows FROM ral_internal_outbox WHERE event_id = ?1",
            [event_id],
            |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)),
        )
        .optional()
        .map_err(database_error)?;
    let (subject, tenant, sources) = record.ok_or_else(|| Failure::new(404, "not_found", "outbox event not found"))?;
    let sources: Vec<(String, i64)> = serde_json::from_str(&sources)
        .map_err(|e| Failure::internal(format!("invalid outbox source provenance: {e}")))?;
    if sources.is_empty() {
        return Err(Failure::internal("outbox has no source participants"));
    }
    if subject == -1 && tenant == -1 {
        if identity.is_some() {
            return Err(Failure::new(403, "forbidden", "outbox producer differs"));
        }
    } else if !identity.is_some_and(|identity| (identity.subject, identity.tenant) == (subject, tenant)) {
        return Err(Failure::new(403, "forbidden", "outbox producer differs"));
    }
    for (table_name, id) in sources {
        let index = tables
            .iter()
            .position(|table| table.name == table_name)
            .ok_or_else(|| Failure::internal("outbox source table is absent"))?;
        let table = &tables[index];
        if id < 0 || subject == -1 && protected_table(table) {
            return Err(Failure::internal("outbox source authority is invalid"));
        }
        current_row(db, schema, tables, index, id, principal, "write")?;
    }
    db.query_row(
        "SELECT payload FROM ral_internal_outbox WHERE event_id = ?1",
        [event_id],
        |row| row.get(0),
    )
    .map_err(database_error)
}

// Trusted worker must first durably publish/ack to the destination. Only
// then may it mark the source event delivered; replay of an event is safe only
// where the destination recognizes the same immutable event ID.
pub(crate) fn mark_outbox_delivered(db: &Connection, event_id: &str) -> Result<bool, Failure> {
    let count = db
        .execute(
            "UPDATE ral_internal_outbox SET delivered = 1 WHERE event_id = ?1 AND delivered = 0",
            [event_id],
        )
        .map_err(database_error)?;
    if count == 0 {
        let exists: bool = db
            .query_row(
                "SELECT EXISTS(SELECT 1 FROM ral_internal_outbox WHERE event_id = ?1)",
                [event_id],
                |row| row.get(0),
            )
            .map_err(database_error)?;
        if !exists {
            return Err(Failure::new(404, "not_found", "outbox event not found"));
        }
    }
    Ok(count == 1)
}

// security::authorize_principal/authorize_access are supplied by the
// integrated runtime, not reimplemented here. Every retry calls these again.
fn live_principal(db: &Connection, tables: &[Table], principal: Principal) -> Result<(), Failure> {
    if tables.iter().any(protected_table) {
        security::authorize_principal(db, principal)?;
    }
    Ok(())
}

fn current_row(
    db: &Connection,
    schema: &Schema,
    tables: &[Table],
    table_index: usize,
    id: i64,
    principal: Principal,
    action: &str,
) -> Result<Vec<i64>, Failure> {
    let table = &tables[table_index];
    let values = read_row(db, table, &schema.statements[table_index], id)?;
    if protected_table(table) {
        security::authorize_access(db, table, &values, principal, id, action)?;
    }
    Ok(values)
}

fn apply(
    db: &Connection,
    schema: &Schema,
    tables: &[Table],
    observed: &[observability::ObservedTable],
    operation: &MultiTransition,
    request: &InputRequest,
    principal: Principal,
    generation: Option<&str>,
) -> Result<(Value, bool), Failure> {
    // SQLite BEGIN IMMEDIATE obtains the database writer lock before this
    // function. Read in a fixed (table index, ID) order for future adapters;
    // distinct aliases of one physical row are rejected before any read.
    live_principal(db, tables, principal)?;
    let mut ordered: Vec<usize> = (0..operation.rows.len()).collect();
    ordered.sort_by_key(|index| (operation.rows[*index].table, request.ids[*index]));
    for pair in ordered.windows(2) {
        let a = pair[0];
        let b = pair[1];
        if operation.rows[a].table == operation.rows[b].table && request.ids[a] == request.ids[b] {
            return Err(Failure::new(
                409,
                "row_alias",
                "transaction participants must identify distinct rows",
            ));
        }
    }
    let mut current = vec![Vec::new(); operation.rows.len()];
    for index in ordered {
        let row = &operation.rows[index];
        current[index] = current_row(db, schema, tables, row.table, request.ids[index], principal, "write")?;
    }
    // The history generation is checked after current authorization, before
    // replay or new effects. Restored old keys cannot silently mint new work.
    evolution::require_generation(db, generation)?;
    let identity = if request.key.is_some() || request.inbox.is_some() {
        identity_bytes(operation, request)
    } else {
        Vec::new()
    };
    let encoded_ids = request.key.as_ref().map(|_| row_ids_bytes(&request.ids));
    let fresh = std::cell::Cell::new(false);
    let body = |db: &Connection| -> Result<Value, Failure> {
        if let Some(key) = &request.key {
            let previous: Option<(String, Vec<u8>, Vec<u8>, String)> = db
                .query_row(
                    "SELECT transition_name, row_ids, params, output FROM ral_internal_multi_operations WHERE key = ?1",
                    [key],
                    |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?)),
                )
                .optional()
                .map_err(database_error)?;
            if let Some((name, ids, parameters, output)) = previous {
                if name != operation.name || ids.as_slice() != encoded_ids.as_deref().unwrap() || parameters != identity
                {
                    return Err(Failure::new(
                        409,
                        "key_conflict",
                        "key belongs to different target or parameters",
                    ));
                }
                return serde_json::from_str(&output)
                    .map_err(|error| Failure::internal(format!("invalid historical output: {error}")));
            }
            let other: bool = db
                .query_row(
                    "SELECT EXISTS(SELECT 1 FROM ral_internal_operations WHERE key = ?1)",
                    [key],
                    |row| row.get(0),
                )
                .map_err(database_error)?;
            if other {
                return Err(Failure::new(
                    409,
                    "key_conflict",
                    "key belongs to different target or parameters",
                ));
            }
        }
        let old: Vec<_> = current.iter().map(Vec::as_slice).collect();
        let mut next: Vec<_> = current.iter().map(|row| vec![0; row.len()]).collect();
        let mut output: Vec<_> = next.iter_mut().map(Vec::as_mut_slice).collect();
        (operation.apply)(&old, &request.args, &mut output)
            .map_err(|reason| Failure::new(409, "guard_rejected", reason))?;
        drop(output);
        for (index, row) in operation.rows.iter().enumerate() {
            let table = &tables[row.table];
            if table
                .owner
                .is_some_and(|owner| current[index][owner] != next[index][owner])
            {
                return Err(Failure::new(
                    500,
                    "immutable_owner",
                    "transaction changed immutable owner",
                ));
            }
            if table
                .tenant
                .is_some_and(|tenant| current[index][tenant] != next[index][tenant])
            {
                return Err(Failure::new(
                    500,
                    "immutable_tenant",
                    "transaction changed immutable tenant",
                ));
            }
            validate_row(table, &next[index])?;
        }
        // SQLite enforces UNIQUE on each UPDATE, not on the transaction's
        // final state. Only participants changing a declared unique key need
        // a two-phase write; ordinary writes retain the direct UPDATE path.
        // Keep every affected row absent until all changed keys have been
        // released, so permutations cannot collide with an old key. Unchanged
        // participants and nonparticipants remain in place and still enforce
        // their unique keys against the final inserts.
        let mut reinsert = Vec::new();
        for (index, row) in operation.rows.iter().enumerate() {
            let table = &tables[row.table];
            if schema.catalog.tables.get(row.table).is_some_and(|spec| {
                spec.uniques.iter().any(|key| {
                    key.fields.iter().any(|field| {
                        table
                            .fields
                            .iter()
                            .position(|column| column.name == *field)
                            .is_some_and(|slot| current[index][slot] != next[index][slot])
                    })
                })
            }) {
                reinsert.push(index);
            }
        }
        let has_foreign_keys = schema.catalog.tables.iter().any(|table| !table.foreign_keys.is_empty());
        if has_foreign_keys {
            // Declared FKs use NO ACTION. Their transient absence is allowed
            // only within this attempt; check the entire final state below.
            db.execute_batch("PRAGMA defer_foreign_keys = ON")
                .map_err(database_error)?;
        }
        for &index in &reinsert {
            let table = &tables[operation.rows[index].table];
            let delete = format!("DELETE FROM {} WHERE \"id\" = ?1", quoted(table.name));
            let changed = db
                .prepare_cached(&delete)
                .map_err(database_error)?
                .execute([request.ids[index]])
                .map_err(database_error)?;
            if changed != 1 {
                return Err(Failure::internal("transaction delete did not affect exactly one row"));
            }
        }
        for (index, row) in operation.rows.iter().enumerate() {
            if reinsert.binary_search(&index).is_ok() {
                let insert = &schema.statements[row.table].insert;
                let changed = db
                    .prepare_cached(insert)
                    .map_err(database_error)?
                    .execute(params_from_iter(
                        std::iter::once(&request.ids[index]).chain(next[index].iter()),
                    ))
                    .map_err(database_error)?;
                if changed != 1 {
                    return Err(Failure::internal("transaction insert did not affect exactly one row"));
                }
            } else if let Some(update) = &schema.statements[row.table].update {
                let changed = db
                    .prepare_cached(update)
                    .map_err(database_error)?
                    .execute(params_from_iter(
                        next[index].iter().chain(std::iter::once(&request.ids[index])),
                    ))
                    .map_err(database_error)?;
                if changed != 1 {
                    return Err(Failure::internal("transaction update did not affect exactly one row"));
                }
            }
        }
        if has_foreign_keys {
            let invalid: Option<(String, i64)> = db
                .query_row("PRAGMA foreign_key_check", [], |row| Ok((row.get(0)?, row.get(1)?)))
                .optional()
                .map_err(database_error)?;
            if invalid.is_some() {
                return Err(Failure::new(
                    409,
                    "constraint_conflict",
                    "transaction violates a declared foreign key",
                ));
            }
        }
        // audit append occurs on fresh effects only, in the same SQLite
        // attempt before outbox/key/inbox receipts and before COMMIT. The
        // observed descriptors are compiler-emitted in table order.
        if !observed.is_empty() {
            for (index, row) in operation.rows.iter().enumerate() {
                if observed[row.table].audit {
                    append_audit(
                        db,
                        &tables[row.table],
                        request.ids[index],
                        operation.name,
                        principal,
                        Some(&current[index]),
                        &next[index],
                        None,
                    )?;
                }
            }
        }
        if let Some(event) = &request.outbox {
            append_outbox(
                db,
                &event.id,
                &event.payload,
                tables,
                operation,
                &request.ids,
                principal,
            )?;
        }
        let mut result = Map::new();
        for (index, row) in operation.rows.iter().enumerate() {
            result.insert(
                row.name.to_owned(),
                row_json(&tables[row.table], request.ids[index], &next[index]),
            );
        }
        let value = Value::Object(result);
        if let Some(key) = &request.key {
            let output = serde_json::to_string(&value).map_err(|error| Failure::internal(error.to_string()))?;
            db.execute("INSERT INTO ral_internal_multi_operations (key, transition_name, row_ids, params, output) VALUES (?1, ?2, ?3, ?4, ?5)",
                params![key, operation.name, encoded_ids.as_deref().unwrap(), &identity, output]).map_err(database_error)?;
        }
        fresh.set(true);
        Ok(value)
    };
    let value = if let Some(event_id) = &request.inbox {
        // Authorization of every current participant was checked above, even
        // for an already committed event. The inbox identity binds all effects.
        inbox_effect_once(db, event_id, &identity, body).map(|(value, _)| value)
    } else {
        body(db)
    }?;
    Ok((value, fresh.get()))
}

fn historical(value: &str) -> Result<Value, Failure> {
    let result: Value = serde_json::from_str(value)
        .map_err(|error| Failure::internal(format!("invalid historical output: {error}")))?;
    Ok(json!({"status":"committed","result":result}))
}

fn scoped_status(
    db: &Connection,
    schema: &Schema,
    tables: &[Table],
    table_name: &str,
    id_text: &str,
    transition: &str,
    identity: &str,
    key: &str,
    principal: Principal,
    generation: Option<&str>,
) -> Result<Value, Failure> {
    let index = tables
        .iter()
        .position(|table| table.name == table_name)
        .ok_or_else(|| Failure::new(404, "not_found", "unknown table"))?;
    if !id_text.bytes().all(|byte| byte.is_ascii_digit()) || id_text.is_empty() {
        return Err(Failure::new(400, "invalid_input", "invalid row ID"));
    }
    let id: i64 = id_text
        .parse()
        .map_err(|_| Failure::new(400, "invalid_input", "invalid row ID"))?;
    if !tables[index]
        .transitions
        .iter()
        .any(|action| action.name == transition && action.keyed)
    {
        return Err(Failure::new(404, "not_found", "unknown keyed transition"));
    }
    // Current authorization precedes any ledger access, including missing
    // keys and a key belonging to a different target.
    live_principal(db, tables, principal)?;
    let table = &tables[index];
    if typed_table(table) {
        protocol::typed::authorize_status(db, table, &schema.statements[index], id, principal)?;
    } else {
        current_row(db, schema, tables, index, id, principal, "read")?;
    }
    evolution::require_generation(db, generation)?;
    let previous: Option<(String, i64, String, String)> = db
        .query_row(
            "SELECT table_name, row_id, transition_name, output FROM ral_internal_operations WHERE key = ?1",
            [key],
            |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?)),
        )
        .optional()
        .map_err(database_error)?;
    if let Some((name, row_id, action, value)) = previous {
        if name != table_name || row_id != id || action != identity {
            return Err(Failure::new(409, "key_conflict", "key belongs to a different target"));
        }
        return historical(&value);
    }
    Err(Failure::new(404, "not_found", "operation not found"))
}

fn multi_status(
    db: &Connection,
    schema: &Schema,
    tables: &[Table],
    operation: &MultiTransition,
    ids: &[i64],
    key: &str,
    principal: Principal,
    generation: Option<&str>,
) -> Result<Value, Failure> {
    live_principal(db, tables, principal)?;
    let mut ordered: Vec<_> = (0..ids.len()).collect();
    ordered.sort_by_key(|index| (operation.rows[*index].table, ids[*index]));
    for pair in ordered.windows(2) {
        if operation.rows[pair[0]].table == operation.rows[pair[1]].table && ids[pair[0]] == ids[pair[1]] {
            return Err(Failure::new(
                409,
                "row_alias",
                "transaction participants must identify distinct rows",
            ));
        }
    }
    for index in ordered {
        let row = &operation.rows[index];
        current_row(db, schema, tables, row.table, ids[index], principal, "read")?;
    }
    evolution::require_generation(db, generation)?;
    let previous: Option<(String, Vec<u8>, String)> = db
        .query_row(
            "SELECT transition_name, row_ids, output FROM ral_internal_multi_operations WHERE key = ?1",
            [key],
            |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)),
        )
        .optional()
        .map_err(database_error)?;
    if let Some((name, row_ids, value)) = previous {
        if name != operation.name || row_ids != row_ids_bytes(ids) {
            return Err(Failure::new(409, "key_conflict", "key belongs to a different target"));
        }
        return historical(&value);
    }
    Err(Failure::new(404, "not_found", "operation not found"))
}

pub(super) fn dispatch(
    connection: &mut Option<Connection>,
    schema: &Schema,
    tables: &[Table],
    multi: &[MultiTransition],
    observed: &[observability::ObservedTable],
    method: &Method,
    path: &str,
    body: &[u8],
    principal: Principal,
    generation: Option<&str>,
    context: Option<&observability::TraceContext>,
) -> Result<(u16, Value), Failure> {
    if body.len() > BODY_LIMIT {
        return Err(Failure::new(413, "body_too_large", "request body exceeds 65536 bytes"));
    }
    if let Some(route) = path.strip_prefix("/operations/") {
        let pieces: Vec<_> = route.split('/').collect();
        let (offset, version) = match pieces.as_slice() {
            [version, _, _, _, _] if version.starts_with('v') => {
                let decimal = &version[1..];
                if decimal.starts_with('0') || decimal.is_empty() || !decimal.bytes().all(|byte| byte.is_ascii_digit())
                {
                    return Err(Failure::new(400, "invalid_input", "noncanonical operation version"));
                }
                (
                    1,
                    Some(
                        decimal
                            .parse::<u32>()
                            .map_err(|_| Failure::new(400, "invalid_input", "invalid operation version"))?,
                    ),
                )
            }
            [_, _, _, _] => (0, None),
            _ => return Err(Failure::new(404, "not_found", "unknown operation")),
        };
        if (method != &Method::Get && method != &Method::Post)
            || !body.is_empty()
            || !valid_event_id(pieces[offset + 3])
        {
            return Err(Failure::new(404, "not_found", "unknown operation"));
        }
        let identity = if let Some(version) = version {
            let route = schema
                .application
                .routes
                .iter()
                .find(|candidate| {
                    candidate.version == version
                        && candidate.table == pieces[offset]
                        && candidate.transition == Some(pieces[offset + 2])
                        && candidate.method == "POST"
                })
                .ok_or_else(|| Failure::new(404, "not_found", "unknown versioned keyed operation"))?;
            format!("v{version}:{}:{}:{}", route.name, pieces[offset + 2], route.schema_id)
        } else {
            pieces[offset + 2].to_owned()
        };
        return transaction(connection, schema, false, |db| {
            scoped_status(
                db,
                schema,
                tables,
                pieces[offset],
                pieces[offset + 1],
                pieces[offset + 2],
                &identity,
                pieces[offset + 3],
                principal,
                generation,
            )
            .map(|value| (200, value))
        });
    }
    if let Some(route) = path.strip_prefix("/transactions/") {
        let pieces: Vec<_> = route.split('/').collect();
        if pieces.len() == 3 && pieces[1] == "status" {
            if method != &Method::Post || !valid_event_id(pieces[2]) {
                return Err(Failure::new(404, "not_found", "unknown transaction status"));
            }
            let operation = multi
                .iter()
                .find(|operation| operation.name == pieces[0] && operation.keyed)
                .ok_or_else(|| Failure::new(404, "not_found", "unknown keyed transaction"))?;
            let mut decoder = serde_json::Deserializer::from_slice(body);
            let ids = RowsSeed(operation.rows)
                .deserialize(&mut decoder)
                .map_err(|error| Failure::new(400, "invalid_input", error.to_string()))?;
            decoder
                .end()
                .map_err(|error| Failure::new(400, "invalid_input", error.to_string()))?;
            return transaction(connection, schema, false, |db| {
                multi_status(db, schema, tables, operation, &ids, pieces[2], principal, generation)
                    .map(|value| (200, value))
            });
        }
    }
    let name = path
        .strip_prefix("/transactions/")
        .ok_or_else(|| Failure::new(404, "not_found", "unknown route"))?;
    if method != &Method::Post || name.contains('/') {
        return Err(Failure::new(404, "not_found", "unknown transaction"));
    }
    let operation = multi
        .iter()
        .find(|operation| operation.name == name)
        .ok_or_else(|| Failure::new(404, "not_found", "unknown transaction"))?;
    let request = decode_request(body, operation)?;
    let (status, value, fresh) = transaction(connection, schema, true, |db| {
        apply(db, schema, tables, observed, operation, &request, principal, generation)
            .map(|(value, fresh)| (200, value, fresh))
    })?;
    if fresh {
        for row in operation.rows {
            if observed.get(row.table).is_some_and(|setting| setting.events) {
                observability::event(
                    observability::Event::Mutation {
                        table: tables[row.table].name,
                        operation: operation.name,
                    },
                    context,
                );
            }
        }
    }
    Ok((status, value))
}
