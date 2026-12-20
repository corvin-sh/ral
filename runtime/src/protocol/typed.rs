//! Typed route bindings use the same SQLite connection, schema and transaction
//! policy as scalar routes; the descriptor determines the recursive wire shape.
use super::*;
use crate::typed_value;
use rusqlite::types::Value as SqlValue;

fn failure(error: impl Into<String>) -> Failure {
    Failure::new(400, "invalid_input", error)
}
fn stored(error: impl Into<String>) -> Failure {
    Failure::new(500, "invalid_row", error)
}
fn row_value(table: &Table, id: i64, values: &[TypedValue]) -> Result<Value, Failure> {
    let mut object = typed_value::json(table.fields, values).map_err(stored)?;
    object
        .as_object_mut()
        .ok_or_else(|| Failure::internal("typed row is not a record"))?
        .insert("id".into(), Value::from(id));
    Ok(object)
}
fn validate_row(table: &Table, values: &[TypedValue]) -> Result<(), Failure> {
    if values.len() != table.fields.len() {
        return Err(stored("typed row width mismatch"));
    }
    for invariant in table.invariants {
        let Check::Typed(check) = invariant.check else {
            return Err(Failure::internal("scalar invariant on typed table"));
        };
        if !check(values) {
            return Err(Failure::new(500, "invariant_violation", invariant.name));
        }
    }
    Ok(())
}
fn scalars(table: &Table, values: &[TypedValue]) -> Result<Vec<i64>, Failure> {
    if values.len() != table.fields.len() {
        return Err(stored("typed row width mismatch"));
    }
    values
        .iter()
        .zip(table.fields)
        .map(|(value, field)| match (&field.kind, value) {
            (Kind::Int { .. }, TypedValue::Int(n)) => Ok(*n),
            (Kind::Bool, TypedValue::Bool(b)) => Ok(i64::from(*b)),
            (Kind::Enum(_), TypedValue::Enum(index)) => {
                i64::try_from(*index).map_err(|_| stored("enum index exceeds i64"))
            }
            // Policies may only reference Int fields; these zeroes are never read by
            // the authority checker and cannot stand in for a protected index.
            _ => Ok(0),
        })
        .collect()
}
fn authorize(
    db: &Connection,
    table: &Table,
    values: &[TypedValue],
    principal: Principal,
    id: i64,
    action: &str,
) -> Result<(), Failure> {
    if protected_table(table) {
        let projected = scalars(table, values)?;
        security::authorize_access(db, table, &projected, principal, id, action)?;
    }
    Ok(())
}
fn load(db: &Connection, table: &Table, sql: &TableSql, id: i64) -> Result<Vec<TypedValue>, Failure> {
    let mut statement = db.prepare_cached(&sql.select).map_err(database_error)?;
    let mut rows = statement.query([id]).map_err(database_error)?;
    let row = rows
        .next()
        .map_err(database_error)?
        .ok_or_else(|| Failure::new(404, "not_found", "row not found"))?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(table.fields.len())
        .map_err(|_| Failure::new(503, "resource_exhausted", "typed row allocation failed"))?;
    for (index, field) in table.fields.iter().enumerate() {
        let raw = row.get_ref(index + 1).map_err(database_error)?;
        values.push(typed_value::decode_sql(raw, &field.kind).map_err(stored)?);
    }
    validate_row(table, &values)?;
    Ok(values)
}
pub(crate) fn authorize_status(
    db: &Connection,
    table: &Table,
    sql: &TableSql,
    id: i64,
    principal: Principal,
) -> Result<(), Failure> {
    let values = load(db, table, sql, id)?;
    authorize(db, table, &values, principal, id, "read")
}
fn store(
    db: &Connection,
    table: &Table,
    sql: &TableSql,
    id: i64,
    values: &[TypedValue],
    create: bool,
) -> Result<(), Failure> {
    // Encode every field before publishing a SQL write; failure rolls back the
    // enclosing transaction, including audit and keyed history.
    let mut encoded = Vec::new();
    encoded
        .try_reserve_exact(values.len().saturating_add(1))
        .map_err(|_| Failure::new(503, "resource_exhausted", "typed SQL parameter allocation failed"))?;
    if create {
        encoded.push(SqlValue::Integer(id));
    }
    for (field, value) in table.fields.iter().zip(values) {
        encoded.push(typed_value::encode_sql(value, &field.kind).map_err(stored)?);
    }
    validate_row(table, values)?;
    if !create {
        encoded.push(SqlValue::Integer(id));
    }
    let statement = if create {
        &sql.insert
    } else {
        sql.update
            .as_ref()
            .ok_or_else(|| Failure::internal("empty typed update"))?
    };
    let affected = db
        .prepare_cached(statement)
        .map_err(database_error)?
        .execute(params_from_iter(&encoded))
        .map_err(database_error)?;
    if affected != 1 {
        return Err(Failure::internal("typed write did not affect exactly one row"));
    }
    Ok(())
}
fn parse_pairs_typed(
    pairs: Vec<(String, String)>,
    fields: &[Field],
    keyed: bool,
) -> Result<(Option<String>, Vec<TypedValue>), Failure> {
    let mut values = vec![None; fields.len()];
    let mut key = None;
    for (name, text) in pairs {
        if keyed && name == "key" {
            if key.is_some() || text.is_empty() || text.len() > 128 {
                return Err(failure("duplicate or invalid key"));
            }
            key = Some(text);
            continue;
        }
        let index = fields
            .iter()
            .position(|field| field.name == name)
            .ok_or_else(|| failure(format!("unknown field: {name}")))?;
        if values[index].is_some() {
            return Err(failure(format!("duplicate field: {name}")));
        }
        let encoded = match &fields[index].kind {
            Kind::Int { .. } if wire_scalar(&text, &fields[index]).is_ok() => text,
            Kind::Bool if matches!(text.as_str(), "true" | "false") => text,
            Kind::Record { .. } | Kind::Sum(_) => text,
            _ => serde_json::to_string(&text).map_err(|e| failure(e.to_string()))?,
        };
        let payload = format!("{{\"{}\":{encoded}}}", name);
        values[index] = Some(
            typed_value::decode_json(payload.as_bytes(), std::slice::from_ref(&fields[index]))
                .map_err(failure)?
                .pop()
                .ok_or_else(|| failure("missing parsed form value"))?,
        );
    }
    if keyed && key.is_none() {
        return Err(failure("missing key"));
    }
    Ok((
        key,
        values
            .into_iter()
            .enumerate()
            .map(|(index, value)| value.ok_or_else(|| failure(format!("missing field: {}", fields[index].name))))
            .collect::<Result<Vec<_>, _>>()?,
    ))
}
fn decode(
    route: &Route,
    keyed: bool,
    body: &[u8],
    headers: &[Header],
) -> Result<(Option<String>, Vec<TypedValue>), Failure> {
    if body.len() > route.body_limit {
        return Err(Failure::new(413, "body_too_large", "route body limit exceeded"));
    }
    let boundary = content_type(headers, route.format)?;
    let cbor = if route.format == WireFormat::Base64Cbor {
        use base64::Engine;
        let bytes = base64::engine::general_purpose::STANDARD
            .decode(body)
            .map_err(|_| failure("invalid Base64"))?;
        if bytes.len() > route.body_limit {
            return Err(Failure::new(413, "body_too_large", "decoded body limit exceeded"));
        }
        Some(bytes)
    } else {
        None
    };
    let bytes = cbor.as_deref().unwrap_or(body);
    match route.format {
        WireFormat::Json => {
            if keyed {
                let (key, values) = typed_value::decode_keyed_json(bytes, route.body).map_err(failure)?;
                Ok((Some(key), values))
            } else {
                Ok((None, typed_value::decode_json(bytes, route.body).map_err(failure)?))
            }
        }
        WireFormat::Cbor | WireFormat::Base64Cbor => {
            if keyed {
                let (key, values) = typed_value::decode_keyed_cbor(bytes, route.body).map_err(failure)?;
                Ok((Some(key), values))
            } else {
                Ok((None, typed_value::decode_cbor(bytes, route.body).map_err(failure)?))
            }
        }
        WireFormat::Form | WireFormat::Multipart => {
            let pairs = if route.format == WireFormat::Form {
                let text = std::str::from_utf8(body).map_err(|_| failure("invalid form UTF-8"))?;
                url_pairs(text)?
            } else {
                parse_multipart(
                    body.to_vec(),
                    boundary
                        .as_deref()
                        .ok_or_else(|| failure("missing multipart boundary"))?,
                )?
            };
            parse_pairs_typed(pairs, route.body, keyed)
        }
    }
}

fn scalar(value: i64, field: &Field) -> Result<TypedValue, Failure> {
    match &field.kind {
        Kind::Int { .. } => Ok(TypedValue::Int(value)),
        Kind::Bool => Ok(TypedValue::Bool(value == 1)),
        Kind::Enum(_) => Ok(TypedValue::Enum(
            usize::try_from(value).map_err(|_| failure("invalid enum index"))?,
        )),
        _ => Err(failure("non-scalar query or header")),
    }
}

pub(super) fn dispatch(
    connection: &mut Option<Connection>,
    schema: &Schema,
    tables: &[Table],
    table: &Table,
    route: &Route,
    method: &Method,
    id_text: &str,
    body: &[u8],
    headers: &[Header],
    principal: Principal,
    generation: Option<&str>,
    context: Option<observability::TraceContext>,
    lease: Option<&coordination::Lease>,
    query: &[i64],
    header_values: &[i64],
) -> Result<(u16, Value), Failure> {
    if id_text.len() > 1 && id_text.starts_with('0')
        || id_text.is_empty()
        || !id_text.bytes().all(|b| b.is_ascii_digit())
    {
        return Err(failure("noncanonical row ID"));
    }
    let id = id_text.parse::<i64>().map_err(|_| failure("row ID exceeds i64"))?;
    let index = tables
        .iter()
        .position(|candidate| candidate.name == table.name)
        .ok_or_else(|| Failure::internal("typed table missing"))?;
    let sql = &schema.statements[index];
    let transition = route
        .transition
        .map(|name| {
            table
                .transitions
                .iter()
                .find(|candidate| candidate.name == name)
                .ok_or_else(|| Failure::internal("typed transition missing"))
        })
        .transpose()?;
    let (key, mut body_values) = if method == &Method::Get {
        if !body.is_empty() {
            return Err(failure("GET body is not permitted"));
        }
        (None, Vec::new())
    } else {
        decode(route, transition.is_some_and(|action| action.keyed), body, headers)?
    };
    let params: &[Field] = if method == &Method::Get {
        &[]
    } else if let Some(action) = transition {
        action.params
    } else {
        table.fields
    };
    let mut values = Vec::new();
    values
        .try_reserve_exact(params.len())
        .map_err(|_| Failure::new(503, "resource_exhausted", "typed argument allocation failed"))?;
    for field in params {
        let value = if let Some(index) = route.body.iter().position(|candidate| candidate.name == field.name) {
            std::mem::replace(
                body_values
                    .get_mut(index)
                    .ok_or_else(|| failure("body parameter missing"))?,
                TypedValue::Int(0),
            )
        } else if let Some(index) = route.query.iter().position(|candidate| candidate.name == field.name) {
            scalar(
                *query.get(index).ok_or_else(|| failure("query parameter missing"))?,
                field,
            )?
        } else if let Some(index) = route.headers.iter().position(|candidate| candidate.name == field.name) {
            scalar(
                *header_values
                    .get(index)
                    .ok_or_else(|| failure("header parameter missing"))?,
                field,
            )?
        } else {
            return Err(Failure::internal("unbound typed route parameter"));
        };
        values.push(value);
    }
    let identity =
        transition.map(|action| format!("v{}:{}:{}:{}", route.version, route.name, action.name, route.schema_id));
    let encoded = if transition.is_some_and(|action| action.keyed) {
        Some(
            typed_value::encode_identity(identity.as_deref().expect("keyed route"), params, &values)
                .map_err(|error| Failure::new(503, "resource_exhausted", error))?,
        )
    } else {
        None
    };
    let write = method != &Method::Get;
    let (status, result, fresh, operation) = transaction(connection, schema, write, |db| {
        if protected_table(table) {
            security::authorize_principal(db, principal)?;
        }
        let previous = if method == &Method::Get || transition.is_some() {
            if transition.is_some_and(|action| action.keyed) && !protected_table(table) {
                None
            } else {
                let row = load(db, table, sql, id)?;
                authorize(db, table, &row, principal, id, if write { "write" } else { "read" })?;
                Some(row)
            }
        } else {
            let exists: bool = db
                .prepare_cached(&sql.exists)
                .map_err(database_error)?
                .query_row([id], |row| row.get(0))
                .map_err(database_error)?;
            if exists {
                let row = load(db, table, sql, id)?;
                authorize(db, table, &row, principal, id, "write")?;
                return Err(Failure::new(409, "already_exists", "row already exists"));
            }
            authorize(db, table, &values, principal, id, "write")?;
            None
        };
        evolution::require_generation(db, generation)?;
        let audited = schema
            .application
            .observed
            .get(index)
            .is_some_and(|setting| setting.audit);
        if method == &Method::Get {
            return Ok((
                200,
                row_value(
                    table,
                    id,
                    previous
                        .as_deref()
                        .ok_or_else(|| Failure::internal("typed read missing"))?,
                )?,
                false,
                "read",
            ));
        }
        if let Some(action) = transition {
            if let Some(lease) = lease {
                runtime_application::guard_fence(db, schema, table, action, id, principal, lease)?;
            }
            if action.keyed {
                let key = key.as_deref().ok_or_else(|| failure("missing key"))?;
                if !schema.application.multi.is_empty() && multi::multi_key_exists(db, key)? {
                    return Err(Failure::new(
                        409,
                        "key_conflict",
                        "key already belongs to another operation",
                    ));
                }
                let mut statement = db.prepare_cached("SELECT table_name, row_id, transition_name, params, output FROM ral_internal_operations WHERE key = ?1")
                    .map_err(database_error)?;
                let mut rows = statement.query([key]).map_err(database_error)?;
                if let Some(row) = rows.next().map_err(database_error)? {
                    let stored_table: String = row.get(0).map_err(database_error)?;
                    let stored_id: i64 = row.get(1).map_err(database_error)?;
                    let stored_name: String = row.get(2).map_err(database_error)?;
                    let stored_params: Vec<u8> = row.get(3).map_err(database_error)?;
                    if stored_table != table.name
                        || stored_id != id
                        || Some(stored_name.as_str()) != identity.as_deref()
                        || stored_params != *encoded.as_ref().expect("keyed identity")
                    {
                        return Err(Failure::new(
                            409,
                            "key_conflict",
                            "key already belongs to another operation",
                        ));
                    }
                    let output: String = row.get(4).map_err(database_error)?;
                    let output = serde_json::from_str(&output)
                        .map_err(|_| Failure::internal("invalid historical typed output"))?;
                    return Ok((200, output, false, action.name));
                }
            }
            let loaded;
            let old = if let Some(old) = previous.as_deref() {
                old
            } else {
                loaded = load(db, table, sql, id)?;
                authorize(db, table, &loaded, principal, id, "write")?;
                &loaded
            };
            let Apply::Typed(apply) = action.apply else {
                return Err(Failure::internal("scalar callback on typed table"));
            };
            let mut next = old.to_vec();
            apply(old, &values, &mut next).map_err(|reason| Failure::new(409, "guard_rejected", reason))?;
            if next.len() != table.fields.len() {
                return Err(Failure::new(500, "invalid_row", "typed transition changed row width"));
            }
            if table.owner.is_some_and(|i| next[i] != old[i]) || table.tenant.is_some_and(|i| next[i] != old[i]) {
                return Err(Failure::internal("transition changed immutable authority field"));
            }
            store(db, table, sql, id, &next, false)?;
            let result = row_value(table, id, &next)?;
            if let Some(key) = key.as_deref() {
                db.prepare_cached("INSERT INTO ral_internal_operations (key, table_name, row_id, transition_name, params, output) VALUES (?1, ?2, ?3, ?4, ?5, ?6)")
                    .map_err(database_error)?.execute(rusqlite::params![key, table.name, id, identity.as_deref().expect("typed identity"), encoded.as_ref().expect("encoded typed identity"), result.to_string()])
                    .map_err(database_error)?;
            }
            if audited {
                append_audit_value(
                    db,
                    table,
                    id,
                    action.name,
                    principal,
                    Some(row_value(table, id, old)?),
                    result.clone(),
                    key.as_deref(),
                )?;
            }
            Ok((200, result, true, action.name))
        } else {
            if key.is_some() {
                return Err(failure("create cannot carry a key"));
            }
            store(db, table, sql, id, &values, true)?;
            let result = row_value(table, id, &values)?;
            if audited {
                append_audit_value(db, table, id, "create", principal, None, result.clone(), None)?;
            }
            Ok((201, result, true, "create"))
        }
    })?;
    if fresh
        && schema
            .application
            .observed
            .get(index)
            .is_some_and(|setting| setting.events)
    {
        observability::event(
            observability::Event::Mutation {
                table: table.name,
                operation,
            },
            context.as_ref(),
        );
    }
    Ok((status, result))
}
