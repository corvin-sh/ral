use super::*;
use std::io::Write;
use std::path::Path;

pub fn run_application(application: &'static Application) -> Result<(), String> {
    validate_descriptors(application.tables)?;
    for descriptor in application.coordinators {
        if descriptor.allowed_roles.is_empty()
            || descriptor.allowed_roles.len() > 64
            || descriptor.allowed_roles.iter().any(|role| *role < 0)
            || !descriptor
                .name
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        {
            return Err("invalid coordinator descriptor".into());
        }
    }
    for table in application.tables {
        if table.transitions.iter().any(|transition| transition.fence.is_some()) && table.tenant.is_none() {
            return Err("fenced table must bind tenant authority to its lease namespace".into());
        }
    }
    multi::validate(application.tables, application.multi)?;
    work::validate(application.tables, application.queues, application.jobs)?;
    evolution::validate(
        application.tables,
        application.catalog,
        application.evolutions,
        application.retentions,
    )?;
    protocol::validate_routes(application.tables, application.routes)?;
    for table in application.tables {
        for transition in table.transitions {
            if let Some(coordinator) = transition.fence {
                if !application
                    .coordinators
                    .iter()
                    .any(|descriptor| descriptor.name == coordinator)
                {
                    return Err(format!(
                        "fenced transition {}.{} references undeclared coordinator {coordinator}",
                        table.name, transition.name
                    ));
                }
            }
        }
    }
    if !application.observed.is_empty()
        && (application.observed.len() != application.tables.len()
            || application
                .observed
                .iter()
                .zip(application.tables)
                .any(|(setting, table)| setting.table != table.name))
    {
        return Err("observability descriptors must match tables in declaration order".into());
    }
    for store in application.stores {
        if !valid_identifier(store.name)
            || store.max_bytes <= 0
            || store.max_bytes > BODY_LIMIT as i64
            || store.quota_bytes < store.max_bytes
            || application
                .tables
                .iter()
                .any(|table| table.name.eq_ignore_ascii_case(store.name))
        {
            return Err(format!("invalid object store descriptor: {}", store.name));
        }
        for roles in [store.read_roles, store.write_roles] {
            let mut distinct = std::collections::HashSet::new();
            if roles.is_empty() || roles.iter().any(|role| *role < 0 || !distinct.insert(*role)) {
                return Err(format!("invalid object store policy: {}", store.name));
            }
        }
    }
    let mut crypto_names = std::collections::HashSet::new();
    for operation in application.crypto {
        let framed_max = operation
            .input_max
            .iter()
            .try_fold(0usize, |total, max| total.checked_add(*max)?.checked_add(4));
        if !valid_identifier(operation.name)
            || !crypto_names.insert(operation.name)
            || operation.roles.is_empty()
            || operation.roles.iter().any(|role| *role < 0)
            || operation
                .roles
                .iter()
                .copied()
                .collect::<std::collections::HashSet<_>>()
                .len()
                != operation.roles.len()
            || operation.input_fields.len() != operation.input_max.len()
            || operation
                .input_fields
                .iter()
                .zip(operation.input_max)
                .any(|(field, max)| {
                    !valid_identifier(field.name)
                        || !matches!(&field.kind, Kind::Bytes { max_bytes } if *max_bytes == *max)
                })
            || operation
                .input_fields
                .iter()
                .map(|field| field.name)
                .collect::<std::collections::HashSet<_>>()
                .len()
                != operation.input_fields.len()
            || framed_max.is_none_or(|max| max > BODY_LIMIT)
            || operation.output_max > BODY_LIMIT
        {}
    }
    let schema = Schema::application(application)?;
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    match arguments.as_slice() {
        [command, path] if command == "init" => {
            let mut db = open_database(Path::new(path), true).map_err(|error| error.to_string())?;
            initialize(&mut db, &schema).map_err(|error| error.to_string())
        }
        [command, path] if command == "migrate-auth" => {
            let mut db = open_database(Path::new(path), false).map_err(|error| error.to_string())?;
            migrate_security(&mut db, &schema).map_err(|error| error.to_string())
        }
        [command, path] if command == "migrate-audit" => {
            let mut db = open_database(Path::new(path), false).map_err(|error| error.to_string())?;
            migrate_audit(&mut db, &schema).map_err(|error| error.to_string())
        }
        [command, path] if command == "migrate-step" => {
            let mut db = open_database(Path::new(path), false).map_err(|error| error.to_string())?;
            let generation = std::env::var("RAL_HISTORY_GENERATION").ok();
            let complete = evolution::migrate(&mut db, &schema, application.tables, generation.as_deref())
                .map_err(|error| error.to_string())?;
            println!("{}", if complete { "complete" } else { "pending" });
            Ok(())
        }
        [command, path] if command == "migrate-outbox" => {
            let mut db = open_database(Path::new(path), false).map_err(|error| error.to_string())?;
            let generation = std::env::var("RAL_HISTORY_GENERATION").ok();
            evolution::migrate_outbox(&mut db, &schema, generation.as_deref()).map_err(|error| error.to_string())
        }
        [command, path] if command == "migrate" => {
            let mut db = open_database(Path::new(path), false).map_err(|error| error.to_string())?;
            let generation = std::env::var("RAL_HISTORY_GENERATION").ok();
            while !evolution::migrate(&mut db, &schema, application.tables, generation.as_deref()).map_err(|error| error.to_string())? {}
            schema.check(&db).map_err(|error| error.to_string())
        }
        [command, path, table, timestamp] if command == "retain" => {
            let table = table.to_str().ok_or("retention table must be UTF-8")?;
            let now: i64 = timestamp.to_str().ok_or("absolute timestamp must be UTF-8")?.parse()
                .map_err(|_| "absolute timestamp must be a nonnegative signed-64-bit integer")?;
            let mut db = open_database(Path::new(path), false).map_err(|error| error.to_string())?;
            let generation = std::env::var("RAL_HISTORY_GENERATION").ok();
            let deleted = evolution::retain(&mut db, &schema, application.tables, table, now, generation.as_deref()).map_err(|error| error.to_string())?;
            println!("{deleted}");
            Ok(())
        }
        [command, backup, destination, generation] if command == "restore" =>
            restore::restore(Path::new(backup), Path::new(destination),
                generation.to_str().ok_or("generation must be ASCII UTF-8")?, &schema, application.tables),
        [command, path, name, request] if command == "coord" => {
            let name = name.to_str().ok_or("coordinator name must be UTF-8")?;
            let descriptor = application.coordinators.iter().find(|entry| entry.name == name)
                .ok_or("coordinator not declared in RAL source")?;
            let request = request.to_str().ok_or("coordinator request must be UTF-8")?;
            let request = coordination::decode_command(request.as_bytes()).map_err(|error| error.to_string())?;
            let principal = auth::Auth::load()?.cli().map_err(|error| error.to_string())?;
            let mut connection = Some(open_database(Path::new(path), false).map_err(|error| error.to_string())?);
            let (identity, generation) = transaction(&mut connection, &schema, false, |db| {
                evolution::require_generation(db, std::env::var("RAL_HISTORY_GENERATION").ok().as_deref())?;
                let identity = security::authorize_named_resource(db, principal, &format!("coordinator/{name}"),
                    request.action(), descriptor.allowed_roles)?;
                let generation = evolution::history_generation(db).map_err(Failure::internal)?;
                Ok((identity, generation))
            }).map_err(|error| error.to_string())?;
            let result = coordination::execute(name, identity.subject, identity.tenant, generation.as_deref(),
                request).map_err(|error| error.to_string())?;
            let mut stdout = std::io::stdout().lock();
            serde_json::to_writer(&mut stdout, &result).map_err(|error| error.to_string())?;
            stdout.write_all(b"\n").and_then(|()| stdout.flush()).map_err(|error| error.to_string())
        }
        [command, path, name, action, seconds] if command == "coord-delegate" => {
            let name = name.to_str().ok_or("coordinator name must be UTF-8")?;
            let descriptor = application.coordinators.iter().find(|entry| entry.name == name)
                .ok_or("coordinator not declared in RAL source")?;
            let action = action.to_str().ok_or("delegation action must be UTF-8")?;
            if !matches!(action, "read" | "write") { return Err("delegation action must be read or write".into()); }
            let seconds: i64 = seconds.to_str().ok_or("delegation seconds must be UTF-8")?.parse()
                .map_err(|_| "delegation seconds must be an integer")?;
            let principal = auth::Auth::load()?.cli().map_err(|error| error.to_string())?;
            let mut connection = Some(open_database(Path::new(path), false).map_err(|error| error.to_string())?);
            let result = transaction(&mut connection, &schema, true, |db| {
                evolution::require_generation(db, std::env::var("RAL_HISTORY_GENERATION").ok().as_deref())?;
                security::delegate_named(db, principal, &format!("coordinator/{name}"), action,
                    descriptor.allowed_roles, seconds)
            }).map_err(|error| error.to_string())?;
            let mut stdout = std::io::stdout().lock();
            serde_json::to_writer(&mut stdout, &result).map_err(|error| format!("committed, but cannot publish response: {error}"))?;
            stdout.write_all(b"\n").and_then(|()| stdout.flush())
                .map_err(|error| format!("committed, but cannot publish response: {error}"))
        }
        [command, path, name, once] if command == "work" && once == "--once" => {
            let name = name.to_str().ok_or("declared work name must be UTF-8")?;
            let credentials = auth::Auth::load()?;
            let principal = credentials.cli().map_err(|error| error.to_string())?;
            let mut connection = Some(open_database(Path::new(path), false).map_err(|error| error.to_string())?);
            let generation = std::env::var("RAL_HISTORY_GENERATION").ok();
            let result = work::run_once(&mut connection, &schema, application.tables,
                application.queues, application.jobs, name, principal, generation.as_deref())
                .map_err(|error| error.to_string())?;
            let mut stdout = std::io::stdout().lock();
            serde_json::to_writer(&mut stdout, &result)
                .map_err(|error| format!("work committed, but cannot publish result: {error}"))?;
            stdout.write_all(b"\n").and_then(|()| stdout.flush())
                .map_err(|error| format!("work committed, but cannot publish result: {error}"))
        }
        [command, path, name] if command == "crypto" => {
            let name = name.to_str().ok_or("crypto operation name must be UTF-8")?;
            crypto::run(application, &schema, Path::new(path), name)
        }
        [command, path] if command == "serve" => http_server::serve(Path::new(path), "127.0.0.1:8080", application, std::sync::Arc::new(schema)),
        [command, path, address] if command == "serve" => {
            let address = address.to_str().ok_or("bind address must be valid UTF-8")?;
            http_server::serve(Path::new(path), address, application, std::sync::Arc::new(schema))
        }
        [command, path, route, body] if command == "call" => {
            let route = route.to_str().ok_or("route must be valid UTF-8")?;
            let body = body.to_str().ok_or("JSON body must be valid UTF-8")?;
            let credentials = if schema.security_required { Some(auth::Auth::load()?) } else { None };
            let principal = credentials.as_ref().map_or(Ok(Principal::Anonymous), |auth| auth.cli())
                .map_err(|error| error.to_string())?;
            let secret_store = secrets::SecretStore::load_from_env()?;
            let secret = secret_store.as_ref().and_then(|secrets| secrets.lookup("storage_link_key"));
            let mut connection = Some(open_database(Path::new(path), false).map_err(|error| error.to_string())?);
            let generation = std::env::var("RAL_HISTORY_GENERATION").ok();
            let (_, output) = dispatch(&mut connection, &schema, Path::new(path), &Method::Post, route,
                body.as_bytes(), principal, generation.as_deref(), secret, None)
                .map_err(|error| error.to_string())?;
            let mut stdout = std::io::stdout().lock();
            serde_json::to_writer(&mut stdout, &output).map_err(|error| format!("committed, but cannot publish response: {error}"))?;
            stdout.write_all(b"\n").and_then(|()| stdout.flush())
                .map_err(|error| format!("committed, but cannot publish response: {error}"))
        }
        _ => Err("usage: APP init DB | APP migrate-auth DB | APP migrate-audit DB | APP migrate-step DB | APP migrate-outbox DB | APP migrate DB | APP retain DB TABLE TIME | APP restore BACKUP NEW_DB GENERATION | APP work DB NAME --once | APP coord DB NAME JSON | APP coord-delegate DB NAME read|write SECONDS | APP crypto DB NAME < FRAMED_STDIN | APP serve DB [127.0.0.1:PORT] | APP call DB PATH JSON".into()),
    }
}

/// Explicit operator migration; old rows retain unknown historical authority
/// (NULL tenant/epoch), while every new audit record binds the live identity.
fn migrate_audit(connection: &mut Connection, schema: &Schema) -> Result<(), Failure> {
    let mut legacy = Schema::application(schema.application).map_err(Failure::internal)?;
    let old = legacy
        .definitions
        .iter_mut()
        .find(|(name, _)| name == AUDIT_TABLE)
        .ok_or_else(|| Failure::new(400, "invalid_operation", "application has no audited effects"))?;
    old.1 = OLD_AUDIT_SCHEMA.to_owned();
    let tx = connection
        .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
        .map_err(database_error)?;
    legacy.check(&tx)?;
    tx.execute_batch("ALTER TABLE ral_internal_audit RENAME TO ral_internal_audit_legacy")
        .map_err(database_error)?;
    tx.execute_batch(AUDIT_SCHEMA).map_err(database_error)?;
    tx.execute_batch(
        "INSERT INTO ral_internal_audit \
        (seq, table_name, row_id, operation, subject, tenant, epoch, old_state, new_state, operation_key) \
        SELECT seq, table_name, row_id, operation, subject, NULL, NULL, old_state, new_state, operation_key \
        FROM ral_internal_audit_legacy; DROP TABLE ral_internal_audit_legacy",
    )
    .map_err(database_error)?;
    schema.check(&tx)?;
    tx.commit().map_err(|_| {
        Failure::new(
            500,
            "outcome_unknown",
            "audit migration commit outcome unknown; inspect database before retrying",
        )
    })
}

fn migrate_security(connection: &mut Connection, schema: &Schema) -> Result<(), Failure> {
    if !schema.security_required {
        return Err(Failure::new(
            400,
            "invalid_operation",
            "application has no protected surface",
        ));
    }
    let tx = connection
        .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
        .map_err(database_error)?;
    let security = security::schema();
    let count: i64 = tx.query_row("SELECT count(*) FROM sqlite_schema WHERE name LIKE 'ral_internal_%' AND name IN ('ral_internal_sessions', 'ral_internal_revocations', 'ral_internal_challenges', 'ral_internal_capabilities', 'ral_internal_credentials')", [], |row| row.get(0)).map_err(database_error)?;
    if count != 0 {
        return Err(Failure::new(
            500,
            "schema_mismatch",
            "security migration must start from exact old schema",
        ));
    }
    let mut legacy = Schema::application(schema.application).map_err(Failure::internal)?;
    legacy
        .definitions
        .retain(|(name, _)| !security.iter().any(|(expected, _)| name == expected));
    legacy.security_required = false;
    legacy.check(&tx)?;
    for (_, sql) in security {
        tx.execute_batch(&sql).map_err(database_error)?;
    }
    schema.check(&tx)?;
    tx.commit().map_err(|_| {
        Failure::new(
            500,
            "outcome_unknown",
            "auth migration commit outcome unknown; inspect DB before retrying",
        )
    })
}

pub(super) fn authorize_readiness(db: &Connection, schema: &Schema, principal: Principal) -> Result<(), Failure> {
    if !schema.security_required {
        return Ok(());
    }
    let identity = security::authorize_principal(db, principal)?;
    if identity.role != 0 || identity.tenant != 0 || identity.capability.is_some() {
        return Err(Failure::new(403, "forbidden", "operator readiness authority required"));
    }
    Ok(())
}

pub(super) fn readiness(
    connection: &mut Option<Connection>,
    schema: &Schema,
    db_path: &Path,
    principal: Principal,
    scope: Option<&crate::scope::RequestScope>,
) -> Result<(u16, Value), Failure> {
    let check_scope = || {
        scope.map_or(Ok(()), |scope| {
            scope
                .check()
                .map_err(|_| Failure::new(503, "not_ready", "readiness deadline or cancellation"))
        })
    };
    check_scope()?;
    transaction(connection, schema, false, |db| {
        check_scope()?;
        authorize_readiness(db, schema, principal)?;
        let integrity: String = db
            .query_row("PRAGMA quick_check", [], |row| row.get(0))
            .map_err(database_error)?;
        check_scope()?;
        if integrity != "ok" {
            return Err(Failure::new(503, "not_ready", "database integrity check failed"));
        }
        storage::readiness(db, db_path, schema.application.stores, scope)?;
        check_scope()?;
        Ok((
            200,
            json!({"ready": true, "schema": true, "database": true,
            "object_stores": schema.application.stores.len(), "clients": schema.application.clients.len()}),
        ))
    })
    .map_err(|error| {
        if error.status == 403 || error.status == 401 {
            error
        } else {
            Failure::new(503, "not_ready", "database or object store readiness failed")
        }
    })
}

pub(super) fn dispatch(
    connection: &mut Option<Connection>,
    schema: &Schema,
    db_path: &Path,
    method: &Method,
    path: &str,
    body: &[u8],
    principal: Principal,
    generation: Option<&str>,
    secret: Option<&secrets::Secret>,
    context: Option<observability::TraceContext>,
) -> Result<(u16, Value), Failure> {
    let app = schema.application;
    if body.len() > BODY_LIMIT {
        return Err(Failure::new(413, "body_too_large", "request body exceeds 65536 bytes"));
    }
    if method == &Method::Get && path == "/_ready" {
        return readiness(connection, schema, db_path, principal, None);
    }
    if method == &Method::Get && path == "/_metrics" {
        if schema.security_required {
            return Err(Failure::new(
                403,
                "forbidden",
                "protected program metrics require an operator policy",
            ));
        }
        return transaction(connection, schema, false, |_| Ok((200, observability::snapshot())));
    }
    if path.starts_with("/ral/") {
        if !schema.security_required || method != &Method::Post {
            return Err(Failure::new(404, "not_found", "unknown operation"));
        }
        return transaction(connection, schema, true, |db| {
            security::authorize_principal(db, principal)?;
            evolution::require_generation(db, generation)?;
            match path {
                "/ral/session" => {
                    security::consume_challenge(db, principal, body)?;
                    Ok((201, security::create_session(db, principal)?))
                }
                "/ral/session/end" if body.is_empty() || body == b"{}" => {
                    Ok((200, security::end_session(db, principal)?))
                }
                "/ral/session/revoke-all" if body.is_empty() || body == b"{}" => {
                    Ok((200, security::revoke_all(db, principal)?))
                }
                "/ral/challenge" if body.is_empty() || body == b"{}" => Ok((201, security::challenge(db, principal)?)),
                "/ral/challenge/consume" => Ok((200, security::consume_challenge(db, principal, body)?)),
                "/ral/capability" => Ok((201, security::delegate(db, app.tables, schema, principal, body)?)),
                "/ral/capability/revoke" => Ok((200, security::revoke_capability(db, principal, body)?)),
                "/ral/credential/rotate" => {
                    security::consume_challenge(db, principal, body)?;
                    Ok((201, security::rotate_credential(db, principal)?))
                }
                _ => Err(Failure::new(404, "not_found", "unknown operation")),
            }
        });
    }
    if let Some((name, query)) = path.strip_prefix("/queries/").and_then(|name| {
        app.queries
            .iter()
            .find(|query| query.name == name)
            .map(|query| (name, query))
    }) {
        if method != &Method::Post || name.contains('/') {
            return Err(Failure::new(404, "not_found", "unknown declared query"));
        }
        let request = relational::decode_request(body)?;
        return transaction(connection, schema, true, |db| {
            relational::execute_declared_query(
                db,
                app.tables,
                schema,
                app.catalog,
                principal,
                query,
                &request,
                generation,
            )
        });
    }
    if path == "/query" || path == "/batch" {
        if method != &Method::Post || app.catalog.tables.is_empty() {
            return Err(Failure::new(404, "not_found", "relational route unavailable"));
        }
        let request = relational::decode_request(body)?;
        let result = transaction(connection, schema, true, |db| {
            if path == "/query" {
                relational::execute_query(db, app.tables, schema, app.catalog, principal, &request, generation)
            } else {
                relational::execute_batch(db, app.tables, schema, principal, &request, generation)
            }
        })?;
        if path == "/batch" {
            if let (Some(operations), Some(results)) =
                (request["operations"].as_array(), result.1["results"].as_array())
            {
                for (operation, output) in operations.iter().zip(results) {
                    let kind = operation["kind"].as_str().unwrap_or("");
                    let changed = !matches!(kind, "get" | "exists")
                        && !(kind == "create_if_absent" && output["created"] == false);
                    if !changed {
                        continue;
                    }
                    if let Some((index, table)) = app
                        .tables
                        .iter()
                        .enumerate()
                        .find(|(_, table)| Some(table.name) == operation["table"].as_str())
                    {
                        if app.observed.get(index).is_some_and(|setting| setting.events) {
                            observability::event(
                                observability::Event::Mutation {
                                    table: table.name,
                                    operation: "batch",
                                },
                                context.as_ref(),
                            );
                        }
                    }
                }
            }
        }
        return Ok(result);
    }
    if path.starts_with("/transactions/") || path.starts_with("/operations/") {
        return multi::dispatch(
            connection,
            schema,
            app.tables,
            app.multi,
            app.observed,
            method,
            path,
            body,
            principal,
            generation,
            context.as_ref(),
        );
    }
    if path.starts_with("/_work/") {
        // Work authenticates each current target, checks generation, then effects atomically.
        return work::handle(
            connection, schema, app.tables, app.queues, app.jobs, method, path, body, principal, generation,
        )?
        .ok_or_else(|| Failure::new(404, "not_found", "unknown work route"));
    }
    if let Some(route) = path.strip_prefix("/_storage/") {
        let parts: Vec<_> = route.split('/').collect();
        let name = parts.first().copied().unwrap_or("");
        let operation = parts.get(1).copied().unwrap_or("");
        let store = app
            .stores
            .iter()
            .find(|store| store.name == name)
            .ok_or_else(|| Failure::new(404, "not_found", "unknown storage store"))?;
        if operation == "replace-bytes" && method == &Method::Post && parts.len() == 4 {
            let id = parts[2];
            let expected = parts[3]
                .parse::<i64>()
                .map_err(|_| Failure::new(400, "invalid_input", "invalid conditional version"))?;
            return transaction_once(connection, schema, true, |db| {
                let identity = storage::identity(db, principal, store, "replace-bytes", &json!({"id":id}))?;
                evolution::require_generation(db, generation)?;
                storage::replace_binary(db, db_path, store, identity, id, expected, body).map(|value| (200, value))
            });
        }
        let token = parts.get(2).copied();
        if name.is_empty()
            || operation.is_empty()
            || parts.len() > 3
            || !(method == &Method::Post && token.is_none()
                || method == &Method::Get && operation == "open" && token.is_some())
        {
            return Err(Failure::new(404, "not_found", "unknown storage route"));
        }
        let input = if let Some(token) = token {
            json!({"token":token})
        } else {
            storage::decode(operation, body)?
        };
        if operation == "delegate" {
            return transaction_once(connection, schema, true, |db| {
                evolution::require_generation(db, generation)?;
                storage::delegate(db, store, principal, &input).map(|value| (201, value))
            });
        }
        let result = transaction_once(connection, schema, true, |db| {
            let identity = storage::identity(
                db,
                principal,
                store,
                if token.is_some() { "link_open" } else { operation },
                &input,
            )?;
            evolution::require_generation(db, generation)?;
            storage::handle(
                db,
                db_path,
                store,
                identity,
                secret,
                if token.is_some() { "link_open" } else { operation },
                &input,
            )
            .map(|value| {
                (
                    if value.get("state").and_then(Value::as_str) == Some("publishing") {
                        202
                    } else {
                        200
                    },
                    value,
                )
            })
        })?;
        if matches!(operation, "delete" | "abort") {
            if let Some(db) = connection.as_ref() {
                if let Err(error) = storage::cleanup_deleted(db, db_path, app.stores) {
                    eprintln!("committed storage tombstone; deferred file cleanup: {}", error.code);
                }
            }
        }
        return Ok(result);
    }
    handle_identity_with_context(
        connection, schema, app.tables, method, path, body, principal, None, None, None, generation, context,
    )
}

pub(super) fn handle_identity(
    connection: &mut Option<Connection>,
    schema: &Schema,
    tables: &[Table],
    method: &Method,
    path: &str,
    body: &[u8],
    principal: Principal,
    identity: Option<&str>,
    parsed: Option<(Option<String>, Vec<i64>)>,
    lease: Option<coordination::Lease>,
    generation: Option<&str>,
    context: Option<observability::TraceContext>,
) -> Result<(u16, Value), Failure> {
    handle_identity_with_context(
        connection, schema, tables, method, path, body, principal, identity, parsed, lease, generation, context,
    )
}

fn handle_identity_with_context(
    connection: &mut Option<Connection>,
    schema: &Schema,
    tables: &[Table],
    method: &Method,
    path: &str,
    body: &[u8],
    principal: Principal,
    identity: Option<&str>,
    parsed: Option<(Option<String>, Vec<i64>)>,
    lease: Option<coordination::Lease>,
    generation: Option<&str>,
    context: Option<observability::TraceContext>,
) -> Result<(u16, Value), Failure> {
    let mut pieces = path.split('/');
    if pieces.next() != Some("") {
        return Err(Failure::new(404, "not_found", "unknown route"));
    }
    let name = pieces.next().unwrap_or("");
    let id_text = pieces
        .next()
        .ok_or_else(|| Failure::new(404, "not_found", "unknown route"))?;
    let transition_name = pieces.next();
    if pieces.next().is_some() {
        return Err(Failure::new(404, "not_found", "unknown route"));
    }
    let index = tables
        .iter()
        .position(|table| table.name == name)
        .ok_or_else(|| Failure::new(404, "not_found", "unknown table"))?;
    let table = &tables[index];
    if typed_table(table) {
        return Err(Failure::new(
            404,
            "not_found",
            "typed table requires declared versioned route",
        ));
    }
    if id_text.is_empty() || !id_text.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(Failure::new(
            400,
            "invalid_input",
            "id must be a nonnegative signed-64-bit decimal integer",
        ));
    }
    let id: i64 = id_text
        .parse()
        .map_err(|_| Failure::new(400, "invalid_input", "id exceeds signed-64-bit range"))?;
    let sql = &schema.statements[index];
    if protected_table(table) && matches!(principal, Principal::Anonymous) {
        return Err(Failure::new(401, "unauthorized", "valid bearer credential required"));
    }
    let transition = transition_name
        .map(|action| {
            table
                .transitions
                .iter()
                .find(|transition| transition.name == action)
                .ok_or_else(|| Failure::new(404, "not_found", "unknown transition"))
        })
        .transpose()?;
    let operation = match (method, transition) {
        (&Method::Get, None) if body.is_empty() => Operation::Read,
        (&Method::Post, None) => Operation::Create(match parsed {
            Some((None, values)) => values,
            Some((Some(_), _)) => {
                return Err(Failure::new(
                    400,
                    "invalid_input",
                    "create cannot carry an operation key",
                ))
            }
            None => decode(body, table.fields)?,
        }),
        (&Method::Post, Some(action)) => {
            let envelope = if action.fence.is_some() {
                if let Some(lease) = lease {
                    Some((lease, Vec::new()))
                } else {
                    Some(
                        coordination::decode_envelope(body)
                            .map_err(|error| Failure::new(400, "invalid_fence", error.to_string()))?,
                    )
                }
            } else {
                None
            };
            let input = if parsed.is_some() {
                body
            } else {
                envelope.as_ref().map_or(body, |(_, bytes)| bytes.as_slice())
            };
            let (key, args) = match parsed {
                Some(pair) => pair,
                None if action.keyed => {
                    let (key, values) = decode_keyed(input, action.params)?;
                    (Some(key), values)
                }
                None => (None, decode(input, action.params)?),
            };
            match (action.keyed, key, envelope) {
                (true, Some(key), Some((lease, _))) => Operation::FencedKeyed(action, lease, key, args),
                (true, Some(key), None) => Operation::Keyed(action, key, args),
                (false, None, Some((lease, _))) => Operation::Fenced(action, lease, args),
                (false, None, None) => Operation::Transition(action, args),
                _ => return Err(Failure::new(400, "invalid_input", "invalid keyed transition envelope")),
            }
        }
        _ => return Err(Failure::new(404, "not_found", "unknown operation")),
    };
    let write = !matches!(operation, Operation::Read);
    let (status, value, fresh, action) = transaction(connection, schema, write, |db| {
        if protected_table(table) {
            security::authorize_principal(db, principal)?;
        }
        let old = match &operation {
            Operation::Keyed(..) if !protected_table(table) => None,
            Operation::Read
            | Operation::Transition(..)
            | Operation::Keyed(..)
            | Operation::Fenced(..)
            | Operation::FencedKeyed(..) => Some(authorized_read_row(
                db,
                table,
                sql,
                id,
                principal,
                if write { "write" } else { "read" },
            )?),
            Operation::Create(values) => {
                let exists: bool = db
                    .prepare_cached(&sql.exists)
                    .map_err(database_error)?
                    .query_row([id], |r| r.get(0))
                    .map_err(database_error)?;
                if exists {
                    Some(authorized_read_row(db, table, sql, id, principal, "write")?)
                } else {
                    require_owner(db, table, values, principal, id, "write")?;
                    None
                }
            }
        };
        evolution::require_generation(db, generation)?;
        let audited = schema
            .application
            .observed
            .get(index)
            .is_some_and(|setting| setting.audit);
        match &operation {
            Operation::Read => Ok((
                200,
                row_json(table, id, old.as_deref().expect("authorized row")),
                false,
                "read",
            )),
            Operation::Create(values) => {
                create_row(db, table, sql, id, values, principal)?;
                if audited {
                    append_audit(db, table, id, "create", principal, None, values, None)?;
                }
                Ok((201, row_json(table, id, values), true, "create"))
            }
            Operation::Transition(action, args) | Operation::Fenced(action, _, args) => {
                let old = old.as_deref().expect("authorized current row");
                if let Operation::Fenced(_, lease, _) = &operation {
                    guard_fence(db, schema, table, action, id, principal, lease)?;
                }
                let next = transition_row(db, table, sql, action, id, args, old)?;
                if audited {
                    append_audit(db, table, id, action.name, principal, Some(old), &next, None)?;
                }
                Ok((200, row_json(table, id, &next), true, action.name))
            }
            Operation::Keyed(action, key, args) | Operation::FencedKeyed(action, _, key, args) => {
                if let Operation::FencedKeyed(_, lease, _, _) = &operation {
                    guard_fence(db, schema, table, action, id, principal, lease)?;
                }
                let (output, applied) = keyed_transition_row(
                    db,
                    table,
                    sql,
                    action,
                    id,
                    key,
                    args,
                    principal,
                    !schema.application.multi.is_empty(),
                    audited,
                    identity,
                    old.as_deref(),
                )?;
                Ok((200, output, applied, action.name))
            }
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
                operation: action,
            },
            context.as_ref(),
        );
    }
    Ok((status, value))
}

enum Operation<'a> {
    Read,
    Create(Vec<i64>),
    Transition(&'a Transition, Vec<i64>),
    Keyed(&'a Transition, String, Vec<i64>),
    Fenced(&'a Transition, coordination::Lease, Vec<i64>),
    FencedKeyed(&'a Transition, coordination::Lease, String, Vec<i64>),
}

pub(super) fn guard_fence(
    db: &Connection,
    schema: &Schema,
    table: &Table,
    transition: &Transition,
    id: i64,
    principal: Principal,
    lease: &coordination::Lease,
) -> Result<(), Failure> {
    let coordinator = transition
        .fence
        .ok_or_else(|| Failure::internal("missing fence descriptor"))?;
    let descriptor = schema
        .application
        .coordinators
        .iter()
        .find(|entry| entry.name == coordinator)
        .ok_or_else(|| Failure::internal("unknown fence descriptor"))?;
    let identity = security::authorize_named_resource(
        db,
        principal,
        &format!("coordinator/{coordinator}"),
        "write",
        descriptor.allowed_roles,
    )?;
    coordination::guard(
        db,
        coordinator,
        table.name,
        id,
        identity.subject,
        identity.tenant,
        lease,
    )
    .map_err(|error| match error {
        coordination::Error::Unavailable | coordination::Error::Gap => {
            Failure::new(503, "coordinator_unknown", error.to_string())
        }
        coordination::Error::Invalid(_) => Failure::new(500, "coordinator_configuration", error.to_string()),
        coordination::Error::Lost | coordination::Error::ClusterChanged => {
            Failure::new(409, "fence_rejected", error.to_string())
        }
    })
}
