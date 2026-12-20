use super::*;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Barrier;
static TEST_CATALOG: relational::Catalog<'static> = relational::Catalog { tables: &[] };
const fn test_application(tables: &'static [Table]) -> Application {
    Application {
        tables,
        catalog: &TEST_CATALOG,
        queries: &[],
        multi: &[],
        routes: &[],
        clients: &[],
        stores: &[],
        queues: &[],
        jobs: &[],
        coordinators: &[],
        crypto: &[],
        evolutions: &[],
        retentions: &[],
        observed: &[],
    }
}
static PUBLIC_APP: Application = test_application(&TABLES);
static KEYED_APP: Application = test_application(&KEYED_TABLES);
static OWNED_APP: Application = test_application(&OWNED_TABLES);

impl Schema {
    fn new(tables: &'static [Table]) -> Self {
        let application = if std::ptr::eq(tables.as_ptr(), TABLES.as_ptr()) {
            &PUBLIC_APP
        } else if std::ptr::eq(tables.as_ptr(), KEYED_TABLES.as_ptr()) {
            &KEYED_APP
        } else if std::ptr::eq(tables.as_ptr(), OWNED_TABLES.as_ptr()) {
            &OWNED_APP
        } else {
            panic!("unknown test fixture")
        };
        Self::application(application).unwrap()
    }
}

fn handle(
    connection: &mut Option<Connection>,
    schema: &Schema,
    tables: &[Table],
    method: &Method,
    path: &str,
    body: &[u8],
    principal: Principal,
) -> Result<(u16, Value), Failure> {
    runtime_application::handle_identity(
        connection, schema, tables, method, path, body, principal, None, None, None, None, None,
    )
}

static FIELDS: [Field; 4] = [
    Field {
        name: "stock",
        kind: Kind::Int { min: 0, max: 10 },
    },
    Field {
        name: "reserved",
        kind: Kind::Int { min: 0, max: 10 },
    },
    Field {
        name: "enabled",
        kind: Kind::Bool,
    },
    Field {
        name: "status",
        kind: Kind::Enum(&["Open", "Closed"]),
    },
];
static PARAMS: [Field; 1] = [Field {
    name: "q",
    kind: Kind::Int { min: 0, max: 10 },
}];
static RULES: [Rule; 1] = [Rule {
    name: "conservation",
    check: Check::Scalar(|row| row[0] + row[1] == 10),
}];
fn apply_reserve(old: &[i64], params: &[i64], out: &mut [i64]) -> Result<(), &'static str> {
    if params[0] == 0 {
        return Err("positive");
    }
    if old[0] < params[0] {
        return Err("enough");
    }
    let stock = old[0] - params[0];
    let reserved = old[1] + params[0];
    out.copy_from_slice(&[stock, reserved, old[2], old[3]]);
    Ok(())
}
fn apply_invalid_output(old: &[i64], _: &[i64], out: &mut [i64]) -> Result<(), &'static str> {
    out.copy_from_slice(old);
    out[0] = 0;
    Ok(())
}
static TRANSITIONS: [Transition; 2] = [
    Transition {
        name: "reserve",
        keyed: false,
        fence: None,
        params: &PARAMS,
        apply: Apply::Scalar(apply_reserve),
    },
    Transition {
        name: "invalid_output",
        keyed: false,
        fence: None,
        params: &[],
        apply: Apply::Scalar(apply_invalid_output),
    },
];
static TABLES: [Table; 1] = [Table {
    name: "Inventory",
    owner: None,
    tenant: None,
    policies: &[],
    fields: &FIELDS,
    invariants: &RULES,
    transitions: &TRANSITIONS,
}];
const INITIAL: &[u8] = br#"{"stock":5,"reserved":5,"enabled":true,"status":"Open"}"#;

fn memory() -> (Option<Connection>, Schema) {
    let schema = Schema::new(&TABLES);
    let mut connection = Connection::open_in_memory().unwrap();
    initialize(&mut connection, &schema).unwrap();
    (Some(connection), schema)
}

fn create(connection: &mut Option<Connection>, schema: &Schema) {
    let (status, row) = handle(
        connection,
        schema,
        &TABLES,
        &Method::Post,
        "/Inventory/1",
        INITIAL,
        Principal::Anonymous,
    )
    .unwrap();
    assert_eq!(status, 201);
    assert_eq!(
        row,
        json!({"id": 1, "stock": 5, "reserved": 5, "enabled": true, "status": "Open"})
    );
}

fn get(connection: &mut Option<Connection>, schema: &Schema) -> Value {
    let (status, row) = handle(
        connection,
        schema,
        &TABLES,
        &Method::Get,
        "/Inventory/1",
        b"",
        Principal::Anonymous,
    )
    .unwrap();
    assert_eq!(status, 200);
    row
}

#[test]
fn input_is_exact_typed_and_closed() {
    let fields = [
        Field {
            name: "n",
            kind: Kind::Int {
                min: i64::MIN,
                max: i64::MAX,
            },
        },
        Field {
            name: "flag",
            kind: Kind::Bool,
        },
        Field {
            name: "state",
            kind: Kind::Enum(&["Open", "Closed"]),
        },
    ];
    assert_eq!(
        decode(br#"{"n":9223372036854775807,"flag":true,"state":"Closed"}"#, &fields).unwrap(),
        vec![i64::MAX, 1, 1]
    );
    assert_eq!(
        decode(br#"{"n":-9223372036854775808,"flag":false,"state":"Open"}"#, &fields).unwrap(),
        vec![i64::MIN, 0, 0]
    );
    for body in [
        r#"{"n":9223372036854775808,"flag":true,"state":"Open"}"#,
        r#"{"n":-9223372036854775809,"flag":true,"state":"Open"}"#,
        r#"{"n":18446744073709551616,"flag":true,"state":"Open"}"#,
        r#"{"n":1.0,"flag":true,"state":"Open"}"#,
        r#"{"n":1e0,"flag":true,"state":"Open"}"#,
        r#"{"n":null,"flag":true,"state":"Open"}"#,
        r#"{"n":true,"flag":true,"state":"Open"}"#,
        r#"{"n":"1","flag":true,"state":"Open"}"#,
        r#"{"n":1,"flag":1,"state":"Open"}"#,
        r#"{"n":1,"flag":true,"state":0}"#,
        r#"{"n":1,"flag":true,"state":"open"}"#,
        r#"{"n":1,"flag":true,"state":"Open","extra":0}"#,
        r#"{"n":1,"flag":true}"#,
        r#"{"n":1,"n":2,"flag":true,"state":"Open"}"#,
        r#"{"n":1,"\u006e":2,"flag":true,"state":"Open"}"#,
        r#"{"n":1,"flag":true,"state":"Open"} {}"#,
        r#"[]"#,
        r#"null"#,
    ] {
        assert_eq!(
            decode(body.as_bytes(), &fields).unwrap_err().status,
            400,
            "accepted {body}"
        );
    }
    assert_eq!(decode(&vec![b' '; BODY_LIMIT + 1], &fields).unwrap_err().status, 413);
    let mut exact_limit = b"{}".to_vec();
    exact_limit.resize(BODY_LIMIT, b' ');
    assert!(decode(&exact_limit, &[]).is_ok());
}

#[test]
fn create_read_transition_and_rejections_are_atomic() {
    let (mut connection, schema) = memory();
    create(&mut connection, &schema);
    assert_eq!(
        handle(
            &mut connection,
            &schema,
            &TABLES,
            &Method::Post,
            "/Inventory/1",
            INITIAL,
            Principal::Anonymous
        )
        .unwrap_err()
        .status,
        409
    );
    assert_eq!(
        handle(
            &mut connection,
            &schema,
            &TABLES,
            &Method::Get,
            "/Inventory/2",
            b"",
            Principal::Anonymous
        )
        .unwrap_err()
        .status,
        404
    );
    for path in ["/Inventory/-1", "/Inventory/9223372036854775808", "/Inventory/+1"] {
        assert_eq!(
            handle(
                &mut connection,
                &schema,
                &TABLES,
                &Method::Post,
                path,
                INITIAL,
                Principal::Anonymous
            )
            .unwrap_err()
            .status,
            400
        );
    }
    for (body, expected_status, reason) in [
        (br#"{"q":0}"#.as_slice(), 409, "positive"),
        (br#"{"q":6}"#.as_slice(), 409, "enough"),
        (br#"{"q":11}"#.as_slice(), 400, ""),
        (br#"{"q":1,"q":2}"#.as_slice(), 400, ""),
    ] {
        let before = get(&mut connection, &schema);
        let error = handle(
            &mut connection,
            &schema,
            &TABLES,
            &Method::Post,
            "/Inventory/1/reserve",
            body,
            Principal::Anonymous,
        )
        .unwrap_err();
        assert_eq!(error.status, expected_status);
        if !reason.is_empty() {
            assert_eq!(error.message, reason);
        }
        assert_eq!(get(&mut connection, &schema), before);
    }
    let error = handle(
        &mut connection,
        &schema,
        &TABLES,
        &Method::Post,
        "/Inventory/1/invalid_output",
        b"{}",
        Principal::Anonymous,
    )
    .unwrap_err();
    assert_eq!(error.code, "invariant_violation");
    assert_eq!(get(&mut connection, &schema)["stock"], 5);
    let (status, row) = handle(
        &mut connection,
        &schema,
        &TABLES,
        &Method::Post,
        "/Inventory/1/reserve",
        br#"{"q":3}"#,
        Principal::Anonymous,
    )
    .unwrap();
    assert_eq!(status, 200);
    assert_eq!(row["stock"], 2);
    assert_eq!(row["reserved"], 8);
    assert_eq!(get(&mut connection, &schema), row);
    let error = handle(
        &mut connection,
        &schema,
        &TABLES,
        &Method::Post,
        "/Inventory/2",
        br#"{"stock":1,"reserved":1,"enabled":true,"status":"Open"}"#,
        Principal::Anonymous,
    )
    .unwrap_err();
    assert_eq!(error.code, "invariant_violation");
    assert_eq!(
        handle(
            &mut connection,
            &schema,
            &TABLES,
            &Method::Get,
            "/Inventory/2",
            b"",
            Principal::Anonymous
        )
        .unwrap_err()
        .status,
        404
    );
}

#[test]
fn invalid_stored_rows_and_schema_are_refused() {
    let (mut connection, schema) = memory();
    create(&mut connection, &schema);
    connection
        .as_ref()
        .unwrap()
        .execute("UPDATE Inventory SET stock = 4 WHERE id = 1", [])
        .unwrap();
    let error = handle(
        &mut connection,
        &schema,
        &TABLES,
        &Method::Post,
        "/Inventory/1/reserve",
        br#"{"q":1}"#,
        Principal::Anonymous,
    )
    .unwrap_err();
    assert_eq!(error.code, "invariant_violation");
    assert_eq!(
        connection
            .as_ref()
            .unwrap()
            .query_row("SELECT stock FROM Inventory", [], |row| row.get::<_, i64>(0))
            .unwrap(),
        4
    );
    connection
        .as_ref()
        .unwrap()
        .execute("UPDATE Inventory SET stock = 5 WHERE id = 1", [])
        .unwrap();
    for (ddl, cleanup) in [
        ("CREATE VIEW spy AS SELECT * FROM Inventory", "DROP VIEW spy"),
        ("CREATE TABLE unmanaged (n INTEGER)", "DROP TABLE unmanaged"),
        ("CREATE INDEX extra_index ON Inventory(stock)", "DROP INDEX extra_index"),
        (
            "CREATE TRIGGER surprise AFTER UPDATE ON Inventory BEGIN DELETE FROM Inventory; END",
            "DROP TRIGGER surprise",
        ),
    ] {
        connection.as_ref().unwrap().execute_batch(ddl).unwrap();
        let error = handle(
            &mut connection,
            &schema,
            &TABLES,
            &Method::Post,
            "/Inventory/1/reserve",
            br#"{"q":1}"#,
            Principal::Anonymous,
        )
        .unwrap_err();
        assert_eq!(error.code, "schema_mismatch");
        connection.as_ref().unwrap().execute_batch(cleanup).unwrap();
        assert_eq!(get(&mut connection, &schema)["stock"], 5);
    }
    connection
        .as_ref()
        .unwrap()
        .execute_batch("ALTER TABLE Inventory ADD COLUMN other INTEGER")
        .unwrap();
    assert_eq!(
        handle(
            &mut connection,
            &schema,
            &TABLES,
            &Method::Get,
            "/Inventory/1",
            b"",
            Principal::Anonymous
        )
        .unwrap_err()
        .code,
        "schema_mismatch"
    );
}

#[test]
fn initialization_is_transactional_and_refuses_unmanaged_databases() {
    let mut connection = Connection::open_in_memory().unwrap();
    let schema = Schema::new(&TABLES);
    connection
        .execute_batch("CREATE TABLE owned_by_someone_else (value INTEGER)")
        .unwrap();
    assert_eq!(
        initialize(&mut connection, &schema).unwrap_err().code,
        "schema_mismatch"
    );
    let count: i64 = connection
        .query_row(
            "SELECT count(*) FROM sqlite_schema WHERE name = 'Inventory'",
            [],
            |row| row.get(0),
        )
        .unwrap();
    assert_eq!(count, 0);
    connection.execute_batch("DROP TABLE owned_by_someone_else").unwrap();
    initialize(&mut connection, &schema).unwrap();
    initialize(&mut connection, &schema).unwrap();
    let mut connection = Some(connection);
    let error = transaction::<()>(&mut connection, &schema, true, |db| {
        create_row(
            db,
            &TABLES[0],
            &schema.statements[0],
            1,
            &[5, 5, 1, 0],
            Principal::Anonymous,
        )?;
        Err(Failure::internal("abort after insert"))
    })
    .unwrap_err();
    assert_eq!(error.code, "internal_error");
    assert_eq!(
        handle(
            &mut connection,
            &schema,
            &TABLES,
            &Method::Get,
            "/Inventory/1",
            b"",
            Principal::Anonymous
        )
        .unwrap_err()
        .status,
        404
    );
}

static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);
struct TemporaryDatabase(PathBuf);

impl TemporaryDatabase {
    fn new() -> Self {
        let sequence = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("ral-runtime-{}-{sequence}.sqlite", std::process::id()));
        std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        Self(path)
    }
}

impl Drop for TemporaryDatabase {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

#[test]
fn competing_workers_observe_committed_rows() {
    let file = TemporaryDatabase::new();
    let schema = Schema::new(&TABLES);
    let mut db = open_database(&file.0, false).unwrap();
    initialize(&mut db, &schema).unwrap();
    let mut connection = Some(db);
    create(&mut connection, &schema);
    drop(connection);
    let barrier = Barrier::new(12);
    let statuses = std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for _ in 0..12 {
            let path = &file.0;
            let schema = &schema;
            let barrier = &barrier;
            workers.push(scope.spawn(move || {
                let mut connection = Some(open_database(path, false).unwrap());
                barrier.wait();
                match handle(
                    &mut connection,
                    schema,
                    &TABLES,
                    &Method::Post,
                    "/Inventory/1/reserve",
                    br#"{"q":1}"#,
                    Principal::Anonymous,
                ) {
                    Ok((status, _)) => status,
                    Err(error) => error.status,
                }
            }));
        }
        workers
            .into_iter()
            .map(|worker| worker.join().unwrap())
            .collect::<Vec<_>>()
    });
    assert_eq!(statuses.iter().filter(|status| **status == 200).count(), 5);
    assert_eq!(statuses.iter().filter(|status| **status == 409).count(), 7);
    let mut connection = Some(open_database(&file.0, false).unwrap());
    let row = get(&mut connection, &schema);
    assert_eq!(row["stock"], 0);
    assert_eq!(row["reserved"], 10);
}

#[test]
fn commit_failure_reports_uncertainty_and_discards_connection() {
    let file = TemporaryDatabase::new();
    let schema = Schema::new(&TABLES);
    let mut writer = open_database(&file.0, false).unwrap();
    initialize(&mut writer, &schema).unwrap();
    let mut writer = Some(writer);
    create(&mut writer, &schema);
    let reader = open_database(&file.0, false).unwrap();
    reader.execute_batch("BEGIN").unwrap();
    let _: i64 = reader
        .query_row("SELECT stock FROM Inventory", [], |row| row.get(0))
        .unwrap();
    writer
        .as_ref()
        .unwrap()
        .busy_timeout(Duration::from_millis(10))
        .unwrap();
    let error = handle(
        &mut writer,
        &schema,
        &TABLES,
        &Method::Post,
        "/Inventory/1/reserve",
        br#"{"q":1}"#,
        Principal::Anonymous,
    )
    .unwrap_err();
    assert_eq!(error.code, "outcome_unknown");
    assert!(writer.is_none());
    reader.execute_batch("ROLLBACK").unwrap();
    let mut fresh = Some(open_database(&file.0, false).unwrap());
    assert_eq!(get(&mut fresh, &schema)["stock"], 5);
}

#[test]
fn reserved_names_and_sqlite_collisions_are_rejected() {
    let reserved = [Table {
        name: "SQLITE_secret",
        owner: None,
        tenant: None,
        policies: &[],
        fields: &[],
        invariants: &[],
        transitions: &[],
    }];
    assert!(validate_descriptors(&reserved).is_err());
    for name in ["ral_internal_operations", "RAL_INTERNAL_OPERATIONS"] {
        let reserved = [Table {
            name,
            owner: None,
            tenant: None,
            policies: &[],
            fields: &[],
            invariants: &[],
            transitions: &[],
        }];
        assert!(validate_descriptors(&reserved).is_err());
    }
    let colliding = [
        Table {
            name: "Stock",
            owner: None,
            tenant: None,
            policies: &[],
            fields: &[],
            invariants: &[],
            transitions: &[],
        },
        Table {
            name: "stock",
            owner: None,
            tenant: None,
            policies: &[],
            fields: &[],
            invariants: &[],
            transitions: &[],
        },
    ];
    assert!(validate_descriptors(&colliding).is_err());
    assert!(validate_fields(
        &[Field {
            name: "ID",
            kind: Kind::Bool
        }],
        true
    )
    .is_err());
    assert!(validate_fields(
        &[
            Field {
                name: "x",
                kind: Kind::Bool
            },
            Field {
                name: "X",
                kind: Kind::Bool
            }
        ],
        true
    )
    .is_err());
    assert!(validate_fields(
        &[
            Field {
                name: "x",
                kind: Kind::Bool
            },
            Field {
                name: "X",
                kind: Kind::Bool
            }
        ],
        false
    )
    .is_ok());
}

static KEYED_TRANSITIONS: [Transition; 4] = [
    Transition {
        name: "reserve",
        keyed: true,
        fence: None,
        params: &PARAMS,
        apply: Apply::Scalar(apply_reserve),
    },
    Transition {
        name: "other",
        keyed: true,
        fence: None,
        params: &PARAMS,
        apply: Apply::Scalar(apply_reserve),
    },
    Transition {
        name: "invalid_output",
        keyed: true,
        fence: None,
        params: &[],
        apply: Apply::Scalar(apply_invalid_output),
    },
    Transition {
        name: "ordinary",
        keyed: false,
        fence: None,
        params: &PARAMS,
        apply: Apply::Scalar(apply_reserve),
    },
];
static KEYED_TABLES: [Table; 2] = [
    Table {
        name: "Inventory",
        owner: None,
        tenant: None,
        policies: &[],
        fields: &FIELDS,
        invariants: &RULES,
        transitions: &KEYED_TRANSITIONS,
    },
    Table {
        name: "Other",
        owner: None,
        tenant: None,
        policies: &[],
        fields: &FIELDS,
        invariants: &RULES,
        transitions: &KEYED_TRANSITIONS,
    },
];

fn keyed_memory() -> (Option<Connection>, Schema) {
    let schema = Schema::new(&KEYED_TABLES);
    let mut connection = Connection::open_in_memory().unwrap();
    initialize(&mut connection, &schema).unwrap();
    let mut connection = Some(connection);
    create(&mut connection, &schema);
    (connection, schema)
}

fn keyed_post(
    connection: &mut Option<Connection>,
    schema: &Schema,
    path: &str,
    body: &[u8],
) -> Result<(u16, Value), Failure> {
    handle(
        connection,
        schema,
        &KEYED_TABLES,
        &Method::Post,
        path,
        body,
        Principal::Anonymous,
    )
}

fn ledger_count(connection: &Option<Connection>) -> i64 {
    connection
        .as_ref()
        .unwrap()
        .query_row("SELECT count(*) FROM ral_internal_operations", [], |row| row.get(0))
        .unwrap()
}

#[test]
fn keyed_envelope_is_exact_and_counts_utf8_bytes() {
    for body in [
        r#"{}"#,
        r#"{"key":"a"}"#,
        r#"{"args":{"q":1}}"#,
        r#"{"key":"","args":{"q":1}}"#,
        r#"{"key":1,"args":{"q":1}}"#,
        r#"{"key":null,"args":{"q":1}}"#,
        r#"{"key":"a","key":"a","args":{"q":1}}"#,
        r#"{"key":"a","\u006bey":"a","args":{"q":1}}"#,
        r#"{"key":"a","args":{"q":1},"args":{"q":1}}"#,
        r#"{"key":"a","args":{"q":1},"extra":0}"#,
        r#"{"key":"a","args":{"q":1,"q":1}}"#,
        r#"{"key":"a","args":{"q":1,"\u0071":1}}"#,
        r#"{"key":"a","args":{"q":1,"extra":0}}"#,
        r#"{"key":"a","args":{}}"#,
        r#"{"key":"a","args":[]}"#,
        r#"{"key":"a","args":null}"#,
        r#"{"key":"a","args":{"q":1.0}}"#,
        r#"{"key":"a","args":{"q":true}}"#,
        r#"{"key":"a","args":{"q":11}}"#,
        r#"{"key":"a","args":{"q":1}} {}"#,
        r#"{"key":"\ud800","args":{"q":1}}"#,
        r#"[]"#,
        r#"null"#,
    ] {
        assert_eq!(
            decode_keyed(body.as_bytes(), &PARAMS).unwrap_err().status,
            400,
            "accepted {body}"
        );
    }
    assert_eq!(
        decode_keyed(b"{\"key\":\"\xff\",\"args\":{\"q\":1}}", &PARAMS)
            .unwrap_err()
            .status,
        400
    );
    for key in ["a".repeat(128), "é".repeat(64)] {
        let body = format!(r#"{{"args":{{"q":1}},"key":"{key}"}}"#);
        assert_eq!(decode_keyed(body.as_bytes(), &PARAMS).unwrap(), (key, vec![1]));
    }
    for key in ["a".repeat(129), "é".repeat(65)] {
        let body = format!(r#"{{"key":"{key}","args":{{"q":1}}}}"#);
        assert_eq!(decode_keyed(body.as_bytes(), &PARAMS).unwrap_err().status, 400);
    }
    assert_eq!(
        decode_keyed(&vec![b' '; BODY_LIMIT + 1], &PARAMS).unwrap_err().status,
        413
    );
    assert_eq!(
        decode_keyed(br#"{"key":"empty","args":{}}"#, &[]).unwrap(),
        ("empty".into(), vec![])
    );
}

#[test]
fn keyed_replay_returns_historical_output_without_current_guards() {
    let (mut connection, schema) = keyed_memory();
    let first = keyed_post(
        &mut connection,
        &schema,
        "/Inventory/1/reserve",
        br#"{"key":"first","args":{"q":3}}"#,
    )
    .unwrap();
    assert_eq!(first.0, 200);
    assert_eq!(first.1["stock"], 2);
    keyed_post(
        &mut connection,
        &schema,
        "/Inventory/1/reserve",
        br#"{"key":"second","args":{"q":2}}"#,
    )
    .unwrap();
    assert_eq!(get(&mut connection, &schema)["stock"], 0);
    // Current stock makes the original guard false; decoded spelling/order
    // differences do not distinguish the same key and arguments.
    let replay = keyed_post(
        &mut connection,
        &schema,
        "/Inventory/01/reserve",
        br#"{"args":{"\u0071":3},"key":"\u0066irst"}"#,
    )
    .unwrap();
    assert_eq!(replay, first);
    static CHANGED_TRANSITIONS: [Transition; 1] = [Transition {
        name: "reserve",
        keyed: true,
        fence: None,
        params: &PARAMS,
        apply: Apply::Scalar(|_, _, _| panic!("replay must not invoke changed transition code")),
    }];
    let changed_tables = [Table {
        name: "Inventory",
        owner: None,
        tenant: None,
        policies: &[],
        fields: &FIELDS,
        invariants: &RULES,
        transitions: &CHANGED_TRANSITIONS,
    }];
    let replay = handle(
        &mut connection,
        &schema,
        &changed_tables,
        &Method::Post,
        "/Inventory/1/reserve",
        br#"{"key":"first","args":{"q":3}}"#,
        Principal::Anonymous,
    )
    .unwrap();
    assert_eq!(replay, first);
    assert_eq!(get(&mut connection, &schema)["stock"], 0);
    assert_eq!(ledger_count(&connection), 2);
}

#[test]
fn keyed_keys_are_global_and_conflicts_precede_row_lookup_and_guards() {
    let (mut connection, schema) = keyed_memory();
    keyed_post(
        &mut connection,
        &schema,
        "/Inventory/1/reserve",
        br#"{"key":"shared","args":{"q":3}}"#,
    )
    .unwrap();
    for (path, body) in [
        ("/Inventory/1/reserve", br#"{"key":"shared","args":{"q":0}}"#.as_slice()),
        (
            "/Inventory/999/reserve",
            br#"{"key":"shared","args":{"q":3}}"#.as_slice(),
        ),
        ("/Other/1/reserve", br#"{"key":"shared","args":{"q":3}}"#.as_slice()),
        ("/Inventory/1/other", br#"{"key":"shared","args":{"q":3}}"#.as_slice()),
    ] {
        let error = keyed_post(&mut connection, &schema, path, body).unwrap_err();
        assert_eq!((error.status, error.code), (409, "key_conflict"));
    }
    assert_eq!(get(&mut connection, &schema)["stock"], 2);
    assert_eq!(ledger_count(&connection), 1);
}

#[test]
fn keyed_failures_and_transaction_abort_do_not_consume_keys() {
    let (mut connection, schema) = keyed_memory();
    for (path, body, code) in [
        (
            "/Inventory/1/reserve",
            br#"{"key":"retry","args":{"q":6}}"#.as_slice(),
            "guard_rejected",
        ),
        (
            "/Inventory/2/reserve",
            br#"{"key":"retry","args":{"q":1}}"#.as_slice(),
            "not_found",
        ),
        (
            "/Inventory/1/invalid_output",
            br#"{"key":"retry","args":{}}"#.as_slice(),
            "invariant_violation",
        ),
        (
            "/Inventory/1/reserve",
            br#"{"key":"retry","args":{"q":11}}"#.as_slice(),
            "invalid_input",
        ),
    ] {
        assert_eq!(keyed_post(&mut connection, &schema, path, body).unwrap_err().code, code);
        assert_eq!(ledger_count(&connection), 0);
        assert_eq!(get(&mut connection, &schema)["stock"], 5);
    }
    let error = transaction::<()>(&mut connection, &schema, true, |db| {
        keyed_transition_row(
            db,
            &KEYED_TABLES[0],
            &schema.statements[0],
            &KEYED_TRANSITIONS[0],
            1,
            "retry",
            &[2],
            Principal::Anonymous,
            false,
            false,
            None,
            None,
        )?;
        Err(Failure::internal("abort after row and ledger insert"))
    })
    .unwrap_err();
    assert_eq!(error.code, "internal_error");
    assert_eq!(ledger_count(&connection), 0);
    assert_eq!(get(&mut connection, &schema)["stock"], 5);
    keyed_post(
        &mut connection,
        &schema,
        "/Inventory/1/reserve",
        br#"{"key":"retry","args":{"q":2}}"#,
    )
    .unwrap();
    assert_eq!(ledger_count(&connection), 1);
    assert_eq!(get(&mut connection, &schema)["stock"], 3);
}

#[test]
fn ordinary_routes_keep_their_body_and_repeat_semantics() {
    let (mut connection, schema) = keyed_memory();
    for _ in 0..2 {
        keyed_post(&mut connection, &schema, "/Inventory/1/ordinary", br#"{"q":1}"#).unwrap();
    }
    assert_eq!(get(&mut connection, &schema)["stock"], 3);
    assert_eq!(ledger_count(&connection), 0);
    assert_eq!(
        keyed_post(
            &mut connection,
            &schema,
            "/Inventory/1/ordinary",
            br#"{"key":"x","args":{"q":1}}"#
        )
        .unwrap_err()
        .code,
        "invalid_input"
    );
    assert_eq!(
        keyed_post(&mut connection, &schema, "/Inventory/1/reserve", br#"{"q":1}"#)
            .unwrap_err()
            .code,
        "invalid_input"
    );
    assert_eq!(
        keyed_post(
            &mut connection,
            &schema,
            "/Inventory/2",
            br#"{"key":"x","args":{"stock":5,"reserved":5,"enabled":true,"status":"Open"}}"#
        )
        .unwrap_err()
        .code,
        "invalid_input"
    );
    let (ordinary, _) = memory();
    let count: i64 = ordinary
        .as_ref()
        .unwrap()
        .query_row(
            "SELECT count(*) FROM sqlite_schema WHERE name = 'ral_internal_operations'",
            [],
            |row| row.get(0),
        )
        .unwrap();
    assert_eq!(count, 0);
}

#[test]
fn keyed_ledger_survives_reopen_and_tampered_schema_is_refused() {
    let file = TemporaryDatabase::new();
    let schema = Schema::new(&KEYED_TABLES);
    let mut db = open_database(&file.0, false).unwrap();
    assert_eq!(
        db.query_row("PRAGMA synchronous", [], |row| row.get::<_, i64>(0))
            .unwrap(),
        2
    );
    initialize(&mut db, &schema).unwrap();
    let mut connection = Some(db);
    create(&mut connection, &schema);
    let first = keyed_post(
        &mut connection,
        &schema,
        "/Inventory/1/reserve",
        br#"{"key":"persist","args":{"q":3}}"#,
    )
    .unwrap();
    drop(connection);
    let mut connection = Some(open_database(&file.0, false).unwrap());
    assert_eq!(
        keyed_post(
            &mut connection,
            &schema,
            "/Inventory/1/reserve",
            br#"{"key":"persist","args":{"q":3}}"#
        )
        .unwrap(),
        first
    );
    assert_eq!(ledger_count(&connection), 1);
    connection
        .as_ref()
        .unwrap()
        .execute_batch("ALTER TABLE ral_internal_operations ADD COLUMN extra INTEGER")
        .unwrap();
    drop(connection);
    let mut db = open_database(&file.0, false).unwrap();
    assert_eq!(initialize(&mut db, &schema).unwrap_err().code, "schema_mismatch");
    let mut connection = Some(db);
    assert_eq!(
        keyed_post(
            &mut connection,
            &schema,
            "/Inventory/1/reserve",
            br#"{"key":"persist","args":{"q":3}}"#
        )
        .unwrap_err()
        .code,
        "schema_mismatch"
    );
    assert_eq!(get_raw_stock(&connection), 2);
}

fn get_raw_stock(connection: &Option<Connection>) -> i64 {
    connection
        .as_ref()
        .unwrap()
        .query_row("SELECT stock FROM Inventory WHERE id = 1", [], |row| row.get(0))
        .unwrap()
}

#[test]
fn keyed_commit_failure_reports_uncertainty_without_success() {
    let file = TemporaryDatabase::new();
    let schema = Schema::new(&KEYED_TABLES);
    let mut db = open_database(&file.0, false).unwrap();
    initialize(&mut db, &schema).unwrap();
    let mut writer = Some(db);
    create(&mut writer, &schema);
    let reader = open_database(&file.0, false).unwrap();
    reader.execute_batch("BEGIN").unwrap();
    let _: i64 = reader
        .query_row("SELECT stock FROM Inventory", [], |row| row.get(0))
        .unwrap();
    writer
        .as_ref()
        .unwrap()
        .busy_timeout(Duration::from_millis(10))
        .unwrap();
    let error = keyed_post(
        &mut writer,
        &schema,
        "/Inventory/1/reserve",
        br#"{"key":"uncertain","args":{"q":2}}"#,
    )
    .unwrap_err();
    assert_eq!(error.code, "outcome_unknown");
    assert!(writer.is_none());
    reader.execute_batch("ROLLBACK").unwrap();
    let mut fresh = Some(open_database(&file.0, false).unwrap());
    assert_eq!(get_raw_stock(&fresh), 5);
    assert_eq!(ledger_count(&fresh), 0);
    keyed_post(
        &mut fresh,
        &schema,
        "/Inventory/1/reserve",
        br#"{"key":"uncertain","args":{"q":2}}"#,
    )
    .unwrap();
    assert_eq!(get_raw_stock(&fresh), 3);
    assert_eq!(ledger_count(&fresh), 1);
}

#[test]
fn concurrent_keyed_requests_apply_once() {
    let file = TemporaryDatabase::new();
    let schema = Schema::new(&KEYED_TABLES);
    let mut db = open_database(&file.0, false).unwrap();
    initialize(&mut db, &schema).unwrap();
    let mut connection = Some(db);
    create(&mut connection, &schema);
    drop(connection);
    let barrier = Barrier::new(12);
    let outputs = std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for _ in 0..12 {
            let path = &file.0;
            let schema = &schema;
            let barrier = &barrier;
            workers.push(scope.spawn(move || {
                let mut connection = Some(open_database(path, false).unwrap());
                barrier.wait();
                keyed_post(
                    &mut connection,
                    schema,
                    "/Inventory/1/reserve",
                    br#"{"key":"one","args":{"q":3}}"#,
                )
                .unwrap()
            }));
        }
        workers
            .into_iter()
            .map(|worker| worker.join().unwrap())
            .collect::<Vec<_>>()
    });
    assert!(outputs.iter().all(|output| output == &outputs[0]));
    assert_eq!(outputs[0].0, 200);
    assert_eq!(outputs[0].1["stock"], 2);
    let connection = Some(open_database(&file.0, false).unwrap());
    assert_eq!(get_raw_stock(&connection), 2);
    assert_eq!(ledger_count(&connection), 1);
}

static OWNED_FIELDS: [Field; 5] = [
    Field {
        name: "stock",
        kind: Kind::Int { min: 0, max: 10 },
    },
    Field {
        name: "reserved",
        kind: Kind::Int { min: 0, max: 10 },
    },
    Field {
        name: "enabled",
        kind: Kind::Bool,
    },
    Field {
        name: "status",
        kind: Kind::Enum(&["Open", "Closed"]),
    },
    Field {
        name: "owner_id",
        kind: Kind::Int { min: 0, max: 2 },
    },
];
fn apply_owned_reserve(old: &[i64], params: &[i64], out: &mut [i64]) -> Result<(), &'static str> {
    if old[3] != 0 || old[0] < params[0] || params[0] == 0 {
        return Err("closed or insufficient");
    }
    out.copy_from_slice(old);
    out[0] -= params[0];
    out[1] += params[0];
    Ok(())
}
static OWNED_TRANSITIONS: [Transition; 4] = [
    Transition {
        name: "reserve",
        keyed: true,
        fence: None,
        params: &PARAMS,
        apply: Apply::Scalar(apply_owned_reserve),
    },
    Transition {
        name: "close",
        keyed: false,
        fence: None,
        params: &[],
        apply: Apply::Scalar(|old, _, out| {
            out.copy_from_slice(old);
            out[3] = 1;
            Ok(())
        }),
    },
    Transition {
        name: "ordinary",
        keyed: false,
        fence: None,
        params: &PARAMS,
        apply: Apply::Scalar(apply_owned_reserve),
    },
    Transition {
        name: "reassign",
        keyed: false,
        fence: None,
        params: &[],
        apply: Apply::Scalar(|old, _, out| {
            out.copy_from_slice(old);
            out[4] = 2;
            Ok(())
        }),
    },
];
static OWNED_TABLES: [Table; 2] = [
    Table {
        name: "Inventory",
        owner: Some(4),
        tenant: None,
        policies: &[],
        fields: &OWNED_FIELDS,
        invariants: &RULES,
        transitions: &OWNED_TRANSITIONS,
    },
    Table {
        name: "Other",
        owner: Some(4),
        tenant: None,
        policies: &[],
        fields: &OWNED_FIELDS,
        invariants: &RULES,
        transitions: &OWNED_TRANSITIONS,
    },
];

fn owned_memory() -> (Option<Connection>, Schema) {
    let schema = Schema::new(&OWNED_TABLES);
    let mut connection = Connection::open_in_memory().unwrap();
    initialize(&mut connection, &schema).unwrap();
    (Some(connection), schema)
}

fn owned_request(
    connection: &mut Option<Connection>,
    schema: &Schema,
    subject: i64,
    method: &Method,
    path: &str,
    body: &[u8],
) -> Result<(u16, Value), Failure> {
    handle(
        connection,
        schema,
        &OWNED_TABLES,
        method,
        path,
        body,
        Principal::Subject(subject),
    )
}

#[test]
fn credential_file_is_strict_bounded_private_and_never_echoes_tokens() {
    let token = "a".repeat(32);
    let second = "B".repeat(256);
    let config = format!(
        r#"{{"credentials":[{{"token":"{token}","subject":0}},{{"token":"{second}","subject":9223372036854775807}}]}}"#
    );
    let credentials = auth::Auth::parse(config.as_bytes()).unwrap();
    assert!(matches!(
        credentials.http(&[Header::from_bytes(b"Authorization", format!("Bearer {token}")).unwrap()]),
        Ok(Principal::Subject(0))
    ));
    assert!(matches!(
        credentials.http(&[Header::from_bytes(b"authorization", format!("Bearer {second}")).unwrap()]),
        Ok(Principal::Subject(i64::MAX))
    ));
    for bad in [
        r#"{"credentials":[]}"#.to_owned(),
        r#"{"credentials":[]} {}"#.to_owned(),
        r#"{"credentials":{} }"#.to_owned(),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":-1}}]}}"#),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":1.0}}]}}"#),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":9223372036854775808}}]}}"#),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":true}}]}}"#),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":1,"extra":0}}]}}"#),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":1,"subject":2}}]}}"#),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":1,"\u0073ubject":2}}]}}"#),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":1,"token":"{second}"}}]}}"#),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":1}},{{"token":"{token}","subject":2}}]}}"#),
        format!(
            r#"{{"credentials":[{{"token":"{token}","subject":1}},{{"token":"\u0061{}","subject":2}}]}}"#,
            "a".repeat(31)
        ),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":1}}],"credentials":[]}}"#),
        format!(r#"{{"credentials":[{{"token":"{token}","subject":1}}],"extra":0}}"#),
        format!(r#"{{"credentials":[{{"token":"{}","subject":1}}]}}"#, "a".repeat(31)),
        format!(r#"{{"credentials":[{{"token":"{}","subject":1}}]}}"#, "a".repeat(257)),
        format!(
            r#"{{"credentials":[{{"token":"{}","subject":1}}]}}"#,
            "a".repeat(31) + " "
        ),
        format!(r#"{{"credentials":[{{"token":"{}","subject":1}}]}}"#, "é".repeat(32)),
    ] {
        let error = match auth::Auth::parse(bad.as_bytes()) {
            Ok(_) => panic!("invalid credential mapping accepted"),
            Err(error) => error,
        };
        assert!(!error.contains(&token) && !error.contains(&second));
    }
    assert!(auth::Auth::parse(&vec![b' '; 65537]).is_err());
    let mut exact_limit = config.as_bytes().to_vec();
    exact_limit.resize(65536, b' ');
    assert!(auth::Auth::parse(&exact_limit).is_ok());
    let file = TemporaryDatabase::new();
    std::fs::write(&file.0, &config).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&file.0, std::fs::Permissions::from_mode(0o644)).unwrap();
        assert!(auth::Auth::read_file(&file.0).is_err());
        std::fs::set_permissions(&file.0, std::fs::Permissions::from_mode(0o600)).unwrap();
    }
    let old = auth::Auth::read_file(&file.0).unwrap();
    let replacement = format!(r#"{{"credentials":[{{"token":"{second}","subject":1}}]}}"#);
    std::fs::write(&file.0, &replacement).unwrap();
    let current = auth::Auth::read_file(&file.0).unwrap();
    assert!(old
        .http(&[Header::from_bytes(b"Authorization", format!("Bearer {token}")).unwrap()])
        .is_ok());
    assert_eq!(
        current
            .http(&[Header::from_bytes(b"Authorization", format!("Bearer {token}")).unwrap()])
            .unwrap_err()
            .status,
        401
    );
    assert!(current
        .http(&[Header::from_bytes(b"Authorization", format!("Bearer {second}")).unwrap()])
        .is_ok());
    std::fs::write(&file.0, vec![b' '; 65537]).unwrap();
    assert!(auth::Auth::read_file(&file.0).is_err());
}

#[test]
fn bearer_headers_are_exact_and_spoofed_principals_do_not_count() {
    let token = "t".repeat(32);
    let credentials =
        auth::Auth::parse(format!(r#"{{"credentials":[{{"token":"{token}","subject":1}}]}}"#).as_bytes()).unwrap();
    let good = Header::from_bytes(b"Authorization", format!("Bearer {token}")).unwrap();
    let spoofed = Header::from_bytes(b"X-RAL-Owner", b"1").unwrap();
    assert!(matches!(
        credentials.http(&[spoofed.clone(), good.clone()]),
        Ok(Principal::Subject(1))
    ));
    for headers in [
        vec![spoofed],
        vec![good.clone(), good.clone()],
        vec![
            good.clone(),
            Header::from_bytes(b"authorization", format!("Bearer {token}")).unwrap(),
        ],
        vec![Header::from_bytes(b"Authorization", format!("bearer {token}")).unwrap()],
        vec![Header::from_bytes(b"Authorization", format!("Bearer  {token}")).unwrap()],
        vec![Header::from_bytes(b"Authorization", format!("Bearer {token} ")).unwrap()],
        vec![Header::from_bytes(b"Authorization", format!("Bearer {token}, Bearer {token}")).unwrap()],
        vec![Header::from_bytes(b"Authorization", format!("Bearer {}x", "t".repeat(31))).unwrap()],
        vec![Header::from_bytes(b"Authorization", format!("Basic {token}")).unwrap()],
    ] {
        let error = credentials.http(&headers).expect_err("malformed credential accepted");
        assert_eq!((error.status, error.code), (401, "unauthorized"));
        assert!(!error.message.contains(&token));
    }
}

#[test]
fn protected_current_owner_precedes_keyed_replay_and_conflict() {
    let (mut connection, schema) = owned_memory();
    let initial_1 = br#"{"stock":5,"reserved":5,"enabled":true,"status":"Open","owner_id":1}"#;
    let initial_2 = br#"{"stock":5,"reserved":5,"enabled":true,"status":"Open","owner_id":2}"#;
    assert_eq!(
        owned_request(&mut connection, &schema, 3, &Method::Post, "/Inventory/3", initial_2)
            .unwrap_err()
            .status,
        403
    );
    assert_eq!(
        owned_request(
            &mut connection,
            &schema,
            3,
            &Method::Post,
            "/Inventory/3",
            br#"{"stock":5,"reserved":5,"enabled":true,"status":"Open","owner_id":3}"#
        )
        .unwrap_err()
        .status,
        400
    );
    assert_eq!(
        handle(
            &mut connection,
            &schema,
            &OWNED_TABLES,
            &Method::Post,
            "/Inventory/1",
            initial_1,
            Principal::Anonymous
        )
        .unwrap_err()
        .status,
        401
    );
    assert_eq!(
        owned_request(&mut connection, &schema, 2, &Method::Post, "/Inventory/1", initial_1)
            .unwrap_err()
            .status,
        403
    );
    assert_eq!(
        owned_request(&mut connection, &schema, 1, &Method::Get, "/Inventory/1", b"")
            .unwrap_err()
            .status,
        404
    );
    owned_request(&mut connection, &schema, 1, &Method::Post, "/Inventory/1", initial_1).unwrap();
    owned_request(&mut connection, &schema, 2, &Method::Post, "/Inventory/2", initial_2).unwrap();
    owned_request(&mut connection, &schema, 2, &Method::Post, "/Other/1", initial_2).unwrap();
    for (subject, body, expected) in [
        (2, initial_1.as_slice(), 403),
        (2, initial_2.as_slice(), 403),
        (1, initial_1.as_slice(), 409),
    ] {
        assert_eq!(
            owned_request(&mut connection, &schema, subject, &Method::Post, "/Inventory/1", body)
                .unwrap_err()
                .status,
            expected
        );
    }
    for method in [&Method::Get, &Method::Post] {
        let path = if method == &Method::Get {
            "/Inventory/1"
        } else {
            "/Inventory/1/ordinary"
        };
        let body = if method == &Method::Get {
            b"".as_slice()
        } else {
            br#"{"q":1}"#.as_slice()
        };
        assert_eq!(
            owned_request(&mut connection, &schema, 2, method, path, body)
                .unwrap_err()
                .status,
            403
        );
    }
    let reserve = br#"{"key":"shared","args":{"q":2}}"#;
    let first = owned_request(
        &mut connection,
        &schema,
        1,
        &Method::Post,
        "/Inventory/1/reserve",
        reserve,
    )
    .unwrap();
    assert_eq!(first.1["stock"], 3);
    assert_eq!(ledger_count(&connection), 1);
    owned_request(&mut connection, &schema, 1, &Method::Post, "/Inventory/1/close", b"{}").unwrap();
    assert_eq!(
        owned_request(
            &mut connection,
            &schema,
            1,
            &Method::Post,
            "/Inventory/1/reserve",
            reserve
        )
        .unwrap(),
        first
    );
    assert_eq!(
        owned_request(
            &mut connection,
            &schema,
            2,
            &Method::Post,
            "/Inventory/1/reserve",
            reserve
        )
        .unwrap_err()
        .status,
        403
    );
    assert_eq!(
        owned_request(&mut connection, &schema, 2, &Method::Post, "/Inventory/1/close", b"{}")
            .unwrap_err()
            .status,
        403
    );
    assert_eq!(
        owned_request(
            &mut connection,
            &schema,
            2,
            &Method::Post,
            "/Inventory/2/reserve",
            reserve
        )
        .unwrap_err()
        .code,
        "key_conflict"
    );
    assert_eq!(
        owned_request(
            &mut connection,
            &schema,
            2,
            &Method::Post,
            "/Inventory/999/reserve",
            reserve
        )
        .unwrap_err()
        .status,
        404
    );
    assert_eq!(
        owned_request(&mut connection, &schema, 1, &Method::Post, "/Other/1/reserve", reserve)
            .unwrap_err()
            .status,
        403
    );
    assert_eq!(
        owned_request(&mut connection, &schema, 2, &Method::Post, "/Other/1/reserve", reserve)
            .unwrap_err()
            .code,
        "key_conflict"
    );
    assert_eq!(
        owned_request(
            &mut connection,
            &schema,
            1,
            &Method::Post,
            "/Inventory/1/reassign",
            b"{}"
        )
        .unwrap_err()
        .code,
        "immutable_owner"
    );
    assert_eq!(
        owned_request(&mut connection, &schema, 1, &Method::Get, "/Inventory/1", b"")
            .unwrap()
            .1["owner_id"],
        1
    );
    assert_eq!(
        owned_request(&mut connection, &schema, 2, &Method::Get, "/Inventory/2", b"")
            .unwrap()
            .1["stock"],
        5
    );
    assert_eq!(ledger_count(&connection), 1);
}

#[test]
fn owner_descriptor_rejects_missing_or_non_numeric_domain() {
    let invalid_index = [Table {
        name: "Invalid",
        owner: Some(5),
        tenant: None,
        policies: &[],
        fields: &OWNED_FIELDS,
        invariants: &[],
        transitions: &[],
    }];
    assert!(validate_descriptors(&invalid_index).is_err());
    let bool_owner = [Table {
        name: "Invalid",
        owner: Some(2),
        tenant: None,
        policies: &[],
        fields: &OWNED_FIELDS,
        invariants: &[],
        transitions: &[],
    }];
    assert!(validate_descriptors(&bool_owner).is_err());
    static NEGATIVE: [Field; 1] = [Field {
        name: "owner",
        kind: Kind::Int { min: -1, max: 5 },
    }];
    let negative_owner = [Table {
        name: "Invalid",
        owner: Some(0),
        tenant: None,
        policies: &[],
        fields: &NEGATIVE,
        invariants: &[],
        transitions: &[],
    }];
    assert!(validate_descriptors(&negative_owner).is_err());
    assert!(validate_descriptors(&OWNED_TABLES).is_ok());
}

#[test]
fn protected_row_and_ledger_survive_reopen_without_identity_bypass() {
    let file = TemporaryDatabase::new();
    let schema = Schema::new(&OWNED_TABLES);
    let mut database = open_database(&file.0, false).unwrap();
    initialize(&mut database, &schema).unwrap();
    let mut connection = Some(database);
    let initial = br#"{"stock":5,"reserved":5,"enabled":true,"status":"Open","owner_id":1}"#;
    owned_request(&mut connection, &schema, 1, &Method::Post, "/Inventory/1", initial).unwrap();
    let request = br#"{"key":"persist-owned","args":{"q":3}}"#;
    let first = owned_request(
        &mut connection,
        &schema,
        1,
        &Method::Post,
        "/Inventory/1/reserve",
        request,
    )
    .unwrap();
    owned_request(&mut connection, &schema, 1, &Method::Post, "/Inventory/1/close", b"{}").unwrap();
    drop(connection);

    let mut connection = Some(open_database(&file.0, false).unwrap());
    assert_eq!(
        owned_request(
            &mut connection,
            &schema,
            2,
            &Method::Post,
            "/Inventory/1/reserve",
            request
        )
        .unwrap_err()
        .status,
        403
    );
    assert_eq!(
        handle(
            &mut connection,
            &schema,
            &OWNED_TABLES,
            &Method::Post,
            "/Inventory/1/reserve",
            request,
            Principal::Anonymous
        )
        .unwrap_err()
        .status,
        401
    );
    assert_eq!(
        owned_request(
            &mut connection,
            &schema,
            1,
            &Method::Post,
            "/Inventory/1/reserve",
            request
        )
        .unwrap(),
        first
    );
    assert_eq!(
        owned_request(&mut connection, &schema, 1, &Method::Get, "/Inventory/1", b"")
            .unwrap()
            .1["status"],
        "Closed"
    );
    assert_eq!(
        owned_request(&mut connection, &schema, 1, &Method::Get, "/Inventory/1", b"")
            .unwrap()
            .1["stock"],
        2
    );
    assert_eq!(ledger_count(&connection), 1);
}

static AUDITED_OBSERVED: [observability::ObservedTable; 2] = [
    observability::ObservedTable {
        table: "Inventory",
        events: false,
        audit: true,
    },
    observability::ObservedTable {
        table: "Other",
        events: false,
        audit: false,
    },
];
static AUDITED_ROWS: [RowBinding; 2] = [
    RowBinding { name: "left", table: 0 },
    RowBinding {
        name: "right",
        table: 0,
    },
];
static AUDITED_MULTI: [MultiTransition; 1] = [MultiTransition {
    name: "transfer",
    keyed: true,
    rows: &AUDITED_ROWS,
    params: &PARAMS,
    apply: |old, args, next| {
        if args[0] <= 0 || old[0][0] < args[0] || old[1][1] < args[0] {
            return Err("insufficient balance");
        }
        next[0].copy_from_slice(old[0]);
        next[1].copy_from_slice(old[1]);
        next[0][0] -= args[0];
        next[0][1] += args[0];
        next[1][0] += args[0];
        next[1][1] -= args[0];
        Ok(())
    },
}];
static AUDITED_APP: Application = Application {
    tables: &OWNED_TABLES,
    catalog: &TEST_CATALOG,
    queries: &[],
    multi: &AUDITED_MULTI,
    routes: &[],
    clients: &[],
    stores: &[],
    queues: &[],
    jobs: &[],
    coordinators: &[],
    crypto: &[],
    evolutions: &[],
    retentions: &[],
    observed: &AUDITED_OBSERVED,
};

#[test]
fn multi_replay_preserves_atomic_audit_and_checks_current_owner() {
    let schema = Schema::application(&AUDITED_APP).unwrap();
    let mut database = Connection::open_in_memory().unwrap();
    initialize(&mut database, &schema).unwrap();
    let mut connection = Some(database);
    let initial = br#"{"stock":5,"reserved":5,"enabled":true,"status":"Open","owner_id":1}"#;
    for id in [1, 2] {
        owned_request(
            &mut connection,
            &schema,
            1,
            &Method::Post,
            &format!("/Inventory/{id}"),
            initial,
        )
        .unwrap();
    }
    let request = br#"{"key":"transfer-1","rows":{"left":1,"right":2},"args":{"q":1}}"#;
    let post = |connection: &mut Option<Connection>, principal| {
        runtime_application::dispatch(
            connection,
            &schema,
            std::path::Path::new(""),
            &Method::Post,
            "/transactions/transfer",
            request,
            principal,
            None,
            None,
            None,
        )
    };
    let first = post(&mut connection, Principal::Subject(1)).unwrap();
    assert_eq!(first.1["left"]["stock"], 4);
    assert_eq!(first.1["right"]["stock"], 6);
    let count = |connection: &Option<Connection>| {
        connection
            .as_ref()
            .unwrap()
            .query_row("SELECT count(*) FROM ral_internal_audit", [], |row| {
                row.get::<_, i64>(0)
            })
            .unwrap()
    };
    assert_eq!(count(&connection), 4);
    let identities: Vec<(i64, i64, i64)> = connection
        .as_ref()
        .unwrap()
        .prepare("SELECT subject,tenant,epoch FROM ral_internal_audit ORDER BY seq")
        .unwrap()
        .query_map([], |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)))
        .unwrap()
        .map(Result::unwrap)
        .collect();
    assert_eq!(identities, vec![(1, 0, 0); 4]);
    assert_eq!(post(&mut connection, Principal::Subject(1)).unwrap(), first);
    assert_eq!(count(&connection), 4);
    connection
        .as_ref()
        .unwrap()
        .execute("UPDATE Inventory SET owner_id = 2 WHERE id = 2", [])
        .unwrap();
    assert_eq!(post(&mut connection, Principal::Subject(1)).unwrap_err().status, 403);
    assert_eq!(count(&connection), 4);
}

#[test]
fn mandatory_audit_insert_failure_rolls_back_business_effect_and_retry_can_commit() {
    let schema = Schema::application(&AUDITED_APP).unwrap();
    let mut database = Connection::open_in_memory().unwrap();
    initialize(&mut database, &schema).unwrap();
    let mut connection = Some(database);
    let row = br#"{"stock":5,"reserved":5,"enabled":true,"status":"Open","owner_id":1}"#;
    for id in [1, 2] {
        owned_request(
            &mut connection,
            &schema,
            1,
            &Method::Post,
            &format!("/Inventory/{id}"),
            row,
        )
        .unwrap();
    }
    let request = br#"{"key":"audit-boundary","rows":{"left":1,"right":2},"args":{"q":1}}"#;
    let apply = |db: &mut Option<Connection>| {
        runtime_application::dispatch(
            db,
            &schema,
            std::path::Path::new(""),
            &Method::Post,
            "/transactions/transfer",
            request,
            Principal::Subject(1),
            None,
            None,
            None,
        )
    };
    // TEMP trigger leaves the declared main schema unchanged. It injects the
    // audit writer failure *after* checked row updates inside BEGIN IMMEDIATE.
    connection
        .as_ref()
        .unwrap()
        .execute_batch(
            "CREATE TEMP TRIGGER fail_audit BEFORE INSERT ON main.ral_internal_audit \
         BEGIN SELECT RAISE(ABORT, 'audit unavailable'); END;",
        )
        .unwrap();
    assert!(apply(&mut connection).is_err());
    let db = connection.as_ref().unwrap();
    let before: Vec<i64> = [1, 2]
        .into_iter()
        .map(|id| {
            db.query_row("SELECT stock FROM Inventory WHERE id=?1", [id], |row| row.get(0))
                .unwrap()
        })
        .collect();
    assert_eq!(before, vec![5, 5]);
    assert_eq!(
        db.query_row("SELECT count(*) FROM ral_internal_audit", [], |row| row
            .get::<_, i64>(0))
            .unwrap(),
        2
    );
    db.execute_batch("DROP TRIGGER fail_audit").unwrap();
    assert_eq!(apply(&mut connection).unwrap().1["left"]["stock"], 4);
    assert_eq!(
        connection
            .as_ref()
            .unwrap()
            .query_row("SELECT count(*) FROM ral_internal_audit", [], |row| row
                .get::<_, i64>(0))
            .unwrap(),
        4
    );
}

static SWAP_ITEM_FIELDS: [Field; 1] = [Field {
    name: "value",
    kind: Kind::Int { min: 1, max: 3 },
}];
static SWAP_LINK_FIELDS: [Field; 2] = [
    Field {
        name: "item_id",
        kind: Kind::Int { min: 0, max: 10 },
    },
    Field {
        name: "value",
        kind: Kind::Int { min: 1, max: 3 },
    },
];
static SWAP_TABLES: [Table; 2] = [
    Table {
        name: "Items",
        owner: None,
        tenant: None,
        policies: &[],
        fields: &SWAP_ITEM_FIELDS,
        invariants: &[],
        transitions: &[],
    },
    Table {
        name: "Links",
        owner: None,
        tenant: None,
        policies: &[],
        fields: &SWAP_LINK_FIELDS,
        invariants: &[],
        transitions: &[],
    },
];
static SWAP_UNIQUES: [relational::Key; 2] = [
    relational::Key { fields: &["value"] },
    relational::Key {
        fields: &["id", "value"],
    },
];
static SWAP_FKS: [relational::ForeignKey; 1] = [relational::ForeignKey {
    fields: &["item_id", "value"],
    target: "Items",
    target_fields: &["id", "value"],
}];
static SWAP_CATALOG_TABLES: [relational::TableSchema; 2] = [
    relational::TableSchema {
        name: "Items",
        version: 1,
        uniques: &SWAP_UNIQUES,
        indexes: &[],
        foreign_keys: &[],
    },
    relational::TableSchema {
        name: "Links",
        version: 1,
        uniques: &[],
        indexes: &[],
        foreign_keys: &SWAP_FKS,
    },
];
static SWAP_CATALOG: relational::Catalog<'static> = relational::Catalog {
    tables: &SWAP_CATALOG_TABLES,
};
static SWAP_ROWS: [RowBinding; 4] = [
    RowBinding { name: "left", table: 0 },
    RowBinding {
        name: "right",
        table: 0,
    },
    RowBinding {
        name: "first",
        table: 1,
    },
    RowBinding {
        name: "second",
        table: 1,
    },
];
static SWAP_PAIR: [RowBinding; 2] = [
    RowBinding { name: "left", table: 0 },
    RowBinding {
        name: "right",
        table: 0,
    },
];
static SWAP_MULTI: [MultiTransition; 4] = [
    MultiTransition {
        name: "exchange",
        keyed: true,
        rows: &SWAP_ROWS,
        params: &[],
        apply: |old, _, next| {
            for (new, previous) in next.iter_mut().zip(old) {
                new.copy_from_slice(previous);
            }
            next[0][0] = old[1][0];
            next[1][0] = old[0][0];
            next[2][1] = old[1][0];
            next[3][1] = old[0][0];
            Ok(())
        },
    },
    MultiTransition {
        name: "collision",
        keyed: true,
        rows: &SWAP_PAIR,
        params: &[],
        apply: |old, _, next| {
            for (new, previous) in next.iter_mut().zip(old) {
                new.copy_from_slice(previous);
            }
            next[0][0] = old[1][0];
            Ok(())
        },
    },
    MultiTransition {
        name: "orphan",
        keyed: true,
        rows: &SWAP_PAIR,
        params: &[],
        apply: |old, _, next| {
            for (new, previous) in next.iter_mut().zip(old) {
                new.copy_from_slice(previous);
            }
            next[0][0] = old[1][0];
            next[1][0] = old[0][0];
            Ok(())
        },
    },
    MultiTransition {
        name: "advance",
        keyed: true,
        rows: &SWAP_PAIR,
        params: &[],
        apply: |old, _, next| {
            for (new, previous) in next.iter_mut().zip(old) {
                new.copy_from_slice(previous);
            }
            next[0][0] = old[1][0];
            next[1][0] = old[1][0] + 1;
            Ok(())
        },
    },
];
static SWAP_OBSERVED: [observability::ObservedTable; 2] = [
    observability::ObservedTable {
        table: "Items",
        events: false,
        audit: true,
    },
    observability::ObservedTable {
        table: "Links",
        events: false,
        audit: true,
    },
];
static SWAP_APP: Application = Application {
    tables: &SWAP_TABLES,
    catalog: &SWAP_CATALOG,
    queries: &[],
    multi: &SWAP_MULTI,
    routes: &[],
    clients: &[],
    stores: &[],
    queues: &[],
    jobs: &[],
    coordinators: &[],
    crypto: &[],
    evolutions: &[],
    retentions: &[],
    observed: &SWAP_OBSERVED,
};

#[test]
fn unique_exchange_respects_final_keys_foreign_references_receipts_and_atomic_audit() {
    let schema = Schema::application(&SWAP_APP).unwrap();
    let mut db = Connection::open_in_memory().unwrap();
    initialize(&mut db, &schema).unwrap();
    let mut db = Some(db);
    let call = |db: &mut Option<Connection>, name: &str, request: &[u8]| {
        runtime_application::dispatch(
            db,
            &schema,
            std::path::Path::new(""),
            &Method::Post,
            &format!("/transactions/{name}"),
            request,
            Principal::Anonymous,
            None,
            None,
            None,
        )
    };
    for (id, value) in [(1, 1), (2, 2), (3, 3)] {
        handle(
            &mut db,
            &schema,
            &SWAP_TABLES,
            &Method::Post,
            &format!("/Items/{id}"),
            format!(r#"{{"value":{value}}}"#).as_bytes(),
            Principal::Anonymous,
        )
        .unwrap();
    }
    for (id, item_id, value) in [(11, 1, 1), (12, 2, 2)] {
        handle(
            &mut db,
            &schema,
            &SWAP_TABLES,
            &Method::Post,
            &format!("/Links/{id}"),
            format!(r#"{{"item_id":{item_id},"value":{value}}}"#).as_bytes(),
            Principal::Anonymous,
        )
        .unwrap();
    }
    let pair = br#"{"key":"invalid","rows":{"left":1,"right":2},"args":{}}"#;
    let state = |db: &Option<Connection>| {
        let db = db.as_ref().unwrap();
        let items = db
            .prepare("SELECT id,value FROM Items ORDER BY id")
            .unwrap()
            .query_map([], |row| Ok((row.get::<_, i64>(0)?, row.get::<_, i64>(1)?)))
            .unwrap()
            .map(Result::unwrap)
            .collect::<Vec<_>>();
        let links = db
            .prepare("SELECT id,item_id,value FROM Links ORDER BY id")
            .unwrap()
            .query_map([], |row| {
                Ok((row.get::<_, i64>(0)?, row.get::<_, i64>(1)?, row.get::<_, i64>(2)?))
            })
            .unwrap()
            .map(Result::unwrap)
            .collect::<Vec<_>>();
        (items, links)
    };
    let effects = |db: &Option<Connection>| {
        let db = db.as_ref().unwrap();
        [
            "ral_internal_audit",
            "ral_internal_multi_operations",
            "ral_internal_inbox",
            "ral_internal_outbox",
        ]
        .map(|table| {
            db.query_row(&format!("SELECT count(*) FROM {table}"), [], |row| row.get::<_, i64>(0))
                .unwrap()
        })
    };
    let initial = state(&db);
    assert_eq!(effects(&db), [5, 0, 0, 0]);
    assert_eq!(
        call(&mut db, "collision", pair).unwrap_err().code,
        "constraint_conflict"
    );
    assert_eq!(call(&mut db, "advance", pair).unwrap_err().code, "constraint_conflict");
    assert_eq!(call(&mut db, "orphan", pair).unwrap_err().code, "constraint_conflict");
    assert_eq!(state(&db), initial);
    assert_eq!(effects(&db), [5, 0, 0, 0]);
    let swap = br#"{"key":"swap-1","rows":{"left":1,"right":2,"first":11,"second":12},"args":{},"inbox":"in-1","outbox":{"id":"out-1","payload":"message"}}"#;
    db.as_ref()
        .unwrap()
        .execute_batch(
            "CREATE TEMP TRIGGER reject_swap_audit BEFORE INSERT ON main.ral_internal_audit \
         BEGIN SELECT RAISE(ABORT, 'audit unavailable'); END;",
        )
        .unwrap();
    assert!(call(&mut db, "exchange", swap).is_err());
    assert_eq!(state(&db), initial);
    assert_eq!(effects(&db), [5, 0, 0, 0]);
    db.as_ref()
        .unwrap()
        .execute_batch("DROP TRIGGER reject_swap_audit")
        .unwrap();
    let first = call(&mut db, "exchange", swap).unwrap();
    assert_eq!(first.1["left"]["value"], 2);
    assert_eq!(first.1["right"]["value"], 1);
    assert_eq!(first.1["first"]["value"], 2);
    assert_eq!(first.1["second"]["value"], 1);
    assert_eq!(state(&db), (vec![(1, 2), (2, 1), (3, 3)], vec![(11, 1, 2), (12, 2, 1)]));
    assert_eq!(effects(&db), [9, 1, 1, 1]);
    assert_eq!(call(&mut db, "exchange", swap).unwrap(), first);
    assert_eq!(effects(&db), [9, 1, 1, 1]);
    assert_eq!(
        call(
            &mut db,
            "exchange",
            br#"{"key":"swap-1","rows":{"left":2,"right":1,"first":11,"second":12},"args":{}}"#
        )
        .unwrap_err()
        .code,
        "key_conflict"
    );
    assert_eq!(state(&db), (vec![(1, 2), (2, 1), (3, 3)], vec![(11, 1, 2), (12, 2, 1)]));
    assert_eq!(effects(&db), [9, 1, 1, 1]);
    assert_eq!(
        db.as_ref()
            .unwrap()
            .query_row("PRAGMA foreign_key_check", [], |row| row.get::<_, String>(0))
            .optional()
            .unwrap(),
        None
    );
}

static VERSIONED_ROUTE: [Route; 1] = [Route {
    name: "reserve_v1",
    table: "Inventory",
    transition: Some("reserve"),
    method: "POST",
    version: 1,
    schema_id: "schema1",
    format: WireFormat::Json,
    body_limit: BODY_LIMIT,
    stream: false,
    body: &PARAMS,
    query: &[],
    headers: &[],
}];
static VERSIONED_APP: Application = Application {
    tables: &KEYED_TABLES,
    catalog: &TEST_CATALOG,
    queries: &[],
    multi: &[],
    routes: &VERSIONED_ROUTE,
    clients: &[],
    stores: &[],
    queues: &[],
    jobs: &[],
    coordinators: &[],
    crypto: &[],
    evolutions: &[],
    retentions: &[],
    observed: &[],
};

#[test]
fn versioned_keyed_route_has_retrievable_version_bound_receipt() {
    let schema = Schema::application(&VERSIONED_APP).unwrap();
    let mut database = Connection::open_in_memory().unwrap();
    initialize(&mut database, &schema).unwrap();
    let mut connection = Some(database);
    handle(
        &mut connection,
        &schema,
        &KEYED_TABLES,
        &Method::Post,
        "/Inventory/1",
        INITIAL,
        Principal::Anonymous,
    )
    .unwrap();
    let headers = [Header::from_bytes(b"Content-Type", b"application/json").unwrap()];
    let request = br#"{"key":"v1-key","args":{"q":1}}"#.to_vec();
    let post = |connection: &mut Option<Connection>| {
        protocol::dispatch(
            connection,
            &schema,
            &KEYED_TABLES,
            &VERSIONED_ROUTE,
            &Method::Post,
            "/v1/Inventory/1/reserve",
            request.clone(),
            &headers,
            Principal::Anonymous,
            None,
            None,
            std::path::Path::new(""),
            None,
        )
    };
    let first = post(&mut connection).unwrap();
    assert_eq!(first.value["stock"], 4);
    assert_eq!(post(&mut connection).unwrap().value, first.value);
    assert_eq!(ledger_count(&connection), 1);
    let receipt = runtime_application::dispatch(
        &mut connection,
        &schema,
        std::path::Path::new(""),
        &Method::Get,
        "/operations/v1/Inventory/1/reserve/v1-key",
        b"",
        Principal::Anonymous,
        None,
        None,
        None,
    )
    .unwrap();
    assert_eq!(receipt.1["status"], "committed");
    assert_eq!(receipt.1["result"], first.value);
    assert_eq!(
        runtime_application::dispatch(
            &mut connection,
            &schema,
            std::path::Path::new(""),
            &Method::Get,
            "/operations/Inventory/1/reserve/v1-key",
            b"",
            Principal::Anonymous,
            None,
            None,
            None
        )
        .unwrap_err()
        .code,
        "key_conflict"
    );
}

#[test]
fn revoked_security_requests_do_not_disclose_restored_history() {
    let (mut connection, schema) = owned_memory();
    let db = connection.as_ref().unwrap();
    db.execute_batch(evolution::HISTORY_SQL).unwrap();
    db.execute("INSERT INTO ral_internal_history VALUES (1, 'restored-generation')", [])
        .unwrap();
    db.execute(
        "INSERT INTO ral_internal_revocations (subject, tenant, disabled) VALUES (1, 0, 1)",
        [],
    )
    .unwrap();
    for generation in [None, Some("old-generation"), Some("restored-generation")] {
        let error = runtime_application::dispatch(
            &mut connection,
            &schema,
            Path::new(""),
            &Method::Post,
            "/ral/challenge",
            b"{}",
            Principal::Subject(1),
            generation,
            None,
            None,
        )
        .unwrap_err();
        assert_eq!((error.status, error.code), (401, "unauthorized"));
    }
    let error = runtime_application::dispatch(
        &mut connection,
        &schema,
        Path::new(""),
        &Method::Post,
        "/ral/challenge",
        b"{}",
        Principal::Subject(2),
        None,
        None,
        None,
    )
    .unwrap_err();
    assert_eq!((error.status, error.code), (428, "history_required"));
    assert_eq!(
        connection
            .as_ref()
            .unwrap()
            .query_row("SELECT count(*) FROM ral_internal_challenges", [], |row| row
                .get::<_, i64>(0))
            .unwrap(),
        0
    );
}

static TYPED_FIELDS: [Field; 2] = [
    Field {
        name: "label",
        kind: Kind::Text { max_bytes: 16 },
    },
    Field {
        name: "balance",
        kind: Kind::Int { min: 0, max: 10 },
    },
];
static TYPED_PARAMS: [Field; 1] = [Field {
    name: "amount",
    kind: Kind::Int { min: 0, max: 10 },
}];
static TYPED_RULES: [Rule; 1] = [Rule {
    name: "allowed_balance",
    check: Check::Typed(|row| {
        matches!((&row[0], &row[1]),
        (TypedValue::Text(label), TypedValue::Int(balance)) if label == "account" && *balance <= 5)
    }),
}];
static TYPED_ACTIONS: [Transition; 1] = [Transition {
    name: "set",
    keyed: true,
    fence: None,
    params: &TYPED_PARAMS,
    apply: Apply::Typed(|old, args, next| {
        next.clone_from_slice(old);
        next[1] = args[0].clone();
        Ok(())
    }),
}];
static TYPED_TABLES: [Table; 1] = [Table {
    name: "Accounts",
    owner: None,
    tenant: None,
    policies: &[],
    fields: &TYPED_FIELDS,
    invariants: &TYPED_RULES,
    transitions: &TYPED_ACTIONS,
}];
static TYPED_ROUTES: [Route; 3] = [
    Route {
        name: "account_create",
        table: "Accounts",
        transition: None,
        method: "POST",
        version: 1,
        schema_id: "account1",
        format: WireFormat::Json,
        body_limit: BODY_LIMIT,
        stream: false,
        body: &TYPED_FIELDS,
        query: &[],
        headers: &[],
    },
    Route {
        name: "account_get",
        table: "Accounts",
        transition: None,
        method: "GET",
        version: 1,
        schema_id: "account1",
        format: WireFormat::Json,
        body_limit: BODY_LIMIT,
        stream: false,
        body: &[],
        query: &[],
        headers: &[],
    },
    Route {
        name: "account_set",
        table: "Accounts",
        transition: Some("set"),
        method: "POST",
        version: 1,
        schema_id: "account1",
        format: WireFormat::Json,
        body_limit: BODY_LIMIT,
        stream: false,
        body: &TYPED_PARAMS,
        query: &[],
        headers: &[],
    },
];
static TYPED_OBSERVED: [observability::ObservedTable; 1] = [observability::ObservedTable {
    table: "Accounts",
    events: false,
    audit: true,
}];
static TYPED_APP: Application = Application {
    tables: &TYPED_TABLES,
    catalog: &TEST_CATALOG,
    queries: &[],
    multi: &[],
    routes: &TYPED_ROUTES,
    clients: &[],
    stores: &[],
    queues: &[],
    jobs: &[],
    coordinators: &[],
    crypto: &[],
    evolutions: &[],
    retentions: &[],
    observed: &TYPED_OBSERVED,
};

#[test]
fn typed_table_invariant_is_atomic_with_audit_and_keyed_history() {
    validate_descriptors(&TYPED_TABLES).unwrap();
    protocol::validate_routes(&TYPED_TABLES, &TYPED_ROUTES).unwrap();
    let schema = Schema::application(&TYPED_APP).unwrap();
    let mut database = Connection::open_in_memory().unwrap();
    let mismatched = [Table {
        name: "Accounts",
        owner: None,
        tenant: None,
        policies: &[],
        fields: &TYPED_FIELDS,
        invariants: &RULES,
        transitions: &TYPED_ACTIONS,
    }];
    assert!(validate_descriptors(&mismatched).is_err());
    initialize(&mut database, &schema).unwrap();
    let mut connection = Some(database);
    let headers = [Header::from_bytes(b"Content-Type", b"application/json").unwrap()];
    let request = |connection: &mut Option<Connection>, method: &Method, path, body: &[u8]| {
        protocol::dispatch(
            connection,
            &schema,
            &TYPED_TABLES,
            &TYPED_ROUTES,
            method,
            path,
            body.to_vec(),
            &headers,
            Principal::Anonymous,
            None,
            None,
            Path::new(""),
            None,
        )
    };
    let invalid = br#"{"label":"account","balance":7}"#;
    assert_eq!(
        request(&mut connection, &Method::Post, "/v1/Accounts/1", invalid)
            .err()
            .unwrap()
            .code,
        "invariant_violation"
    );
    assert_eq!(
        connection
            .as_ref()
            .unwrap()
            .query_row("SELECT count(*) FROM Accounts", [], |row| row.get::<_, i64>(0))
            .unwrap(),
        0
    );
    let created = request(
        &mut connection,
        &Method::Post,
        "/v1/Accounts/1",
        br#"{"label":"account","balance":3}"#,
    )
    .unwrap();
    assert_eq!(created.value["balance"], 3);
    let failed = br#"{"key":"reusable","args":{"amount":7}}"#;
    assert_eq!(
        request(&mut connection, &Method::Post, "/v1/Accounts/1/set", failed)
            .err()
            .unwrap()
            .code,
        "invariant_violation"
    );
    assert_eq!(
        request(&mut connection, &Method::Get, "/v1/Accounts/1", b"")
            .unwrap()
            .value["balance"],
        3
    );
    assert_eq!(
        connection
            .as_ref()
            .unwrap()
            .query_row("SELECT count(*) FROM ral_internal_operations", [], |row| row
                .get::<_, i64>(0))
            .unwrap(),
        0
    );
    assert_eq!(
        connection
            .as_ref()
            .unwrap()
            .query_row("SELECT count(*) FROM ral_internal_audit", [], |row| row
                .get::<_, i64>(0))
            .unwrap(),
        1
    );
    let valid = br#"{"key":"reusable","args":{"amount":4}}"#;
    assert_eq!(
        request(&mut connection, &Method::Post, "/v1/Accounts/1/set", valid)
            .unwrap()
            .value["balance"],
        4
    );
    assert_eq!(
        request(&mut connection, &Method::Post, "/v1/Accounts/1/set", valid)
            .unwrap()
            .value["balance"],
        4
    );
    assert_eq!(
        connection
            .as_ref()
            .unwrap()
            .query_row("SELECT count(*) FROM ral_internal_operations", [], |row| row
                .get::<_, i64>(0))
            .unwrap(),
        1
    );
    assert_eq!(
        connection
            .as_ref()
            .unwrap()
            .query_row("SELECT count(*) FROM ral_internal_audit", [], |row| row
                .get::<_, i64>(0))
            .unwrap(),
        2
    );
    let receipt = runtime_application::dispatch(
        &mut connection,
        &schema,
        Path::new(""),
        &Method::Get,
        "/operations/v1/Accounts/1/set/reusable",
        b"",
        Principal::Anonymous,
        None,
        None,
        None,
    )
    .unwrap();
    assert_eq!(receipt.1["status"], "committed");
    assert_eq!(receipt.1["result"]["balance"], 4);
    assert_eq!(
        runtime_application::dispatch(
            &mut connection,
            &schema,
            Path::new(""),
            &Method::Get,
            "/Accounts/1",
            b"",
            Principal::Anonymous,
            None,
            None,
            None
        )
        .unwrap_err()
        .code,
        "not_found"
    );
}

static SECURED_TYPED_FIELDS: [Field; 3] = [
    Field {
        name: "label",
        kind: Kind::Text { max_bytes: 16 },
    },
    Field {
        name: "balance",
        kind: Kind::Int { min: 0, max: 10 },
    },
    Field {
        name: "owner_id",
        kind: Kind::Int { min: 0, max: 10 },
    },
];
static SECURED_TYPED_TABLES: [Table; 1] = [Table {
    name: "Accounts",
    owner: Some(2),
    tenant: None,
    policies: &[],
    fields: &SECURED_TYPED_FIELDS,
    invariants: &TYPED_RULES,
    transitions: &TYPED_ACTIONS,
}];
static SECURED_TYPED_ROUTES: [Route; 2] = [
    Route {
        name: "owned_create",
        table: "Accounts",
        transition: None,
        method: "POST",
        version: 1,
        schema_id: "owned1",
        format: WireFormat::Json,
        body_limit: BODY_LIMIT,
        stream: false,
        body: &SECURED_TYPED_FIELDS,
        query: &[],
        headers: &[],
    },
    Route {
        name: "owned_set",
        table: "Accounts",
        transition: Some("set"),
        method: "POST",
        version: 1,
        schema_id: "owned1",
        format: WireFormat::Json,
        body_limit: BODY_LIMIT,
        stream: false,
        body: &TYPED_PARAMS,
        query: &[],
        headers: &[],
    },
];
static SECURED_TYPED_APP: Application = Application {
    tables: &SECURED_TYPED_TABLES,
    catalog: &TEST_CATALOG,
    queries: &[],
    multi: &[],
    routes: &SECURED_TYPED_ROUTES,
    clients: &[],
    stores: &[],
    queues: &[],
    jobs: &[],
    coordinators: &[],
    crypto: &[],
    evolutions: &[],
    retentions: &[],
    observed: &[],
};

#[test]
fn typed_history_requires_current_row_authority_before_receipt_lookup() {
    validate_descriptors(&SECURED_TYPED_TABLES).unwrap();
    protocol::validate_routes(&SECURED_TYPED_TABLES, &SECURED_TYPED_ROUTES).unwrap();
    let schema = Schema::application(&SECURED_TYPED_APP).unwrap();
    let mut database = Connection::open_in_memory().unwrap();
    initialize(&mut database, &schema).unwrap();
    let mut connection = Some(database);
    let headers = [Header::from_bytes(b"Content-Type", b"application/json").unwrap()];
    let request = |db: &mut Option<Connection>, path, body: &[u8]| {
        protocol::dispatch(
            db,
            &schema,
            &SECURED_TYPED_TABLES,
            &SECURED_TYPED_ROUTES,
            &Method::Post,
            path,
            body.to_vec(),
            &headers,
            Principal::Subject(1),
            None,
            None,
            Path::new(""),
            None,
        )
    };
    request(
        &mut connection,
        "/v1/Accounts/1",
        br#"{"label":"account","balance":2,"owner_id":1}"#,
    )
    .unwrap();
    request(
        &mut connection,
        "/v1/Accounts/1/set",
        br#"{"key":"owned-key","args":{"amount":3}}"#,
    )
    .unwrap();
    let receipt = |db: &mut Option<Connection>, subject| {
        runtime_application::dispatch(
            db,
            &schema,
            Path::new(""),
            &Method::Get,
            "/operations/v1/Accounts/1/set/owned-key",
            b"",
            Principal::Subject(subject),
            None,
            None,
            None,
        )
    };
    assert_eq!(receipt(&mut connection, 1).unwrap().1["result"]["balance"], 3);
    connection
        .as_ref()
        .unwrap()
        .execute("UPDATE Accounts SET owner_id = 2 WHERE id = 1", [])
        .unwrap();
    assert_eq!(receipt(&mut connection, 1).unwrap_err().status, 403);
    assert_eq!(receipt(&mut connection, 2).unwrap().1["result"]["balance"], 3);
}
