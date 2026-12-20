use super::*;

static PRODUCTS: [Field; 3] = [
    Field {
        name: "code",
        kind: Kind::Enum(&["Blue", "Green", "Red"]),
    },
    Field {
        name: "stock",
        kind: Kind::Int { min: 0, max: 100 },
    },
    Field {
        name: "revision",
        kind: Kind::Int { min: 0, max: 100 },
    },
];
static RESERVATIONS: [Field; 2] = [
    Field {
        name: "product_id",
        kind: Kind::Int { min: 0, max: 100 },
    },
    Field {
        name: "units",
        kind: Kind::Int { min: 1, max: 100 },
    },
];
static TABLES: [Table; 2] = [
    Table {
        name: "Products",
        owner: None,
        tenant: None,
        policies: &[],
        fields: &PRODUCTS,
        invariants: &[],
        transitions: &[],
    },
    Table {
        name: "Reservations",
        owner: None,
        tenant: None,
        policies: &[],
        fields: &RESERVATIONS,
        invariants: &[],
        transitions: &[],
    },
];
static CATALOG: Catalog<'static> = Catalog {
    tables: &[
        TableSchema {
            name: "Products",
            version: 3,
            uniques: &[Key { fields: &["code"] }],
            indexes: &[Key { fields: &["stock"] }],
            foreign_keys: &[],
        },
        TableSchema {
            name: "Reservations",
            version: 3,
            uniques: &[Key {
                fields: &["product_id"],
            }],
            indexes: &[],
            foreign_keys: &[ForeignKey {
                fields: &["product_id"],
                target: "Products",
                target_fields: &["id"],
            }],
        },
    ],
};
const fn test_application(tables: &'static [Table], catalog: &'static Catalog) -> Application {
    Application {
        tables,
        catalog,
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
static APP: Application = test_application(&TABLES, &CATALOG);

fn handle(
    db: &mut Option<Connection>,
    schema: &Schema,
    _tables: &[Table],
    method: &Method,
    path: &str,
    body: &[u8],
    principal: Principal,
) -> Result<(u16, Value), Failure> {
    runtime_application::dispatch(
        db,
        schema,
        std::path::Path::new(""),
        method,
        path,
        body,
        principal,
        None,
        None,
        None,
    )
}

fn fixture() -> (Option<Connection>, Schema) {
    let schema = Schema::application(&APP).unwrap();
    let mut db = Connection::open_in_memory().unwrap();
    db.execute_batch("PRAGMA foreign_keys = ON; PRAGMA trusted_schema = OFF")
        .unwrap();
    initialize(&mut db, &schema).unwrap();
    (Some(db), schema)
}
fn batch(db: &mut Option<Connection>, schema: &Schema, operations: Value) -> Result<Value, Failure> {
    let body = json!({"operations":operations}).to_string();
    handle(
        db,
        schema,
        &TABLES,
        &Method::Post,
        "/batch",
        body.as_bytes(),
        Principal::Anonymous,
    )
    .map(|(_, response)| response)
}
fn query(db: &mut Option<Connection>, schema: &Schema, request: &Value) -> Result<Value, Failure> {
    handle(
        db,
        schema,
        &TABLES,
        &Method::Post,
        "/query",
        request.to_string().as_bytes(),
        Principal::Anonymous,
    )
    .map(|(_, response)| response)
}

#[test]
fn unique_foreign_key_version_and_atomic_batch_are_observable() {
    let (mut db, schema) = fixture();
    batch(
        &mut db,
        &schema,
        json!([
            {"table":"Products","id":1,"kind":"create","values":{"code":"Blue","stock":10,"revision":0}},
            {"table":"Reservations","id":11,"kind":"create","values":{"product_id":1,"units":2}}
        ]),
    )
    .unwrap();
    assert_eq!(
        batch(
            &mut db,
            &schema,
            json!([
                {"table":"Products","id":2,"kind":"create","values":{"code":"Blue","stock":9,"revision":0}}
            ])
        )
        .unwrap_err()
        .status,
        409
    );
    assert_eq!(
        batch(
            &mut db,
            &schema,
            json!([
                {"table":"Reservations","id":12,"kind":"create","values":{"product_id":1,"units":3}}
            ])
        )
        .unwrap_err()
        .status,
        409
    );
    assert_eq!(
        batch(
            &mut db,
            &schema,
            json!([
                {"table":"Products","id":3,"kind":"create","values":{"code":"Green","stock":5,"revision":0}},
                {"table":"Reservations","id":13,"kind":"create","values":{"product_id":99,"units":1}}
            ])
        )
        .unwrap_err()
        .status,
        409
    );
    assert_eq!(
        batch(&mut db, &schema, json!([{"table":"Products","id":3,"kind":"exists"}])).unwrap()["results"][0]["exists"],
        false
    );
    let version: i64 = db
        .as_ref()
        .unwrap()
        .query_row("PRAGMA user_version", [], |row| row.get(0))
        .unwrap();
    assert_eq!(version, 3);
    db.as_ref().unwrap().execute_batch("PRAGMA user_version = 4").unwrap();
    assert_eq!(
        batch(&mut db, &schema, json!([{"table":"Products","id":1,"kind":"exists"}]))
            .unwrap_err()
            .code,
        "schema_mismatch"
    );
    db.as_ref()
        .unwrap()
        .execute_batch("PRAGMA user_version = 3; DROP INDEX \"ral_unique_Products_0\"")
        .unwrap();
    assert_eq!(
        batch(&mut db, &schema, json!([{"table":"Products","id":1,"kind":"exists"}]))
            .unwrap_err()
            .code,
        "schema_mismatch"
    );
    assert_eq!(
        initialize(db.as_mut().unwrap(), &schema).unwrap_err().code,
        "schema_mismatch"
    );
}

#[test]
fn join_pagination_freezes_result_and_rejects_query_rebinding() {
    let (mut db, schema) = fixture();
    batch(
        &mut db,
        &schema,
        json!([
            {"table":"Products","id":1,"kind":"create","values":{"code":"Blue","stock":8,"revision":0}},
            {"table":"Products","id":2,"kind":"create","values":{"code":"Green","stock":9,"revision":0}},
            {"table":"Reservations","id":11,"kind":"create","values":{"product_id":1,"units":2}},
            {"table":"Reservations","id":12,"kind":"create","values":{"product_id":2,"units":3}}
        ]),
    )
    .unwrap();
    let request = json!({"table":"Reservations","join":"Products","filter":{},
        "project":["a.id","a.units","b.code"],"order":["a.id"],"limit":1,
        "aggregate":{"op":"count"}});
    let first = query(&mut db, &schema, &request).unwrap();
    assert_eq!(first["rows"][0]["a.id"], 11);
    assert_eq!(first["rows"][0]["b.code"], "Blue");
    assert_eq!(first["aggregate"], 2);
    let mut continuation = request.clone();
    continuation["cursor"] = first["cursor"].clone();
    let mut other = continuation.clone();
    other["filter"]["a.id"] = json!(12);
    assert_eq!(query(&mut db, &schema, &other).unwrap_err().status, 400);
    batch(
        &mut db,
        &schema,
        json!([
            {"table":"Reservations","id":12,"kind":"delete"},
            {"table":"Products","id":2,"kind":"delete"},
            {"table":"Products","id":3,"kind":"create","values":{"code":"Red","stock":5,"revision":0}},
            {"table":"Reservations","id":13,"kind":"create","values":{"product_id":3,"units":1}}
        ]),
    )
    .unwrap();
    let second = query(&mut db, &schema, &continuation).unwrap();
    assert_eq!(second["rows"][0]["a.id"], 12);
    assert_eq!(second["rows"][0]["b.code"], "Green");
    assert_eq!(second["cursor"], Value::Null);
    let now = query(&mut db, &schema, &request).unwrap();
    let mut next = request.clone();
    next["cursor"] = now["cursor"].clone();
    assert_eq!(query(&mut db, &schema, &next).unwrap()["rows"][0]["a.id"], 13);
}

#[test]
fn conditional_cas_increment_and_versioned_updates_are_transactional() {
    let (mut db, schema) = fixture();
    batch(
        &mut db,
        &schema,
        json!([{"table":"Products","id":1,"kind":"create","values":{"code":"Blue","stock":8,"revision":0}}]),
    )
    .unwrap();
    let rejected = batch(
        &mut db,
        &schema,
        json!([
            {"table":"Products","id":1,"kind":"increment","values":{"stock":3}},
            {"table":"Products","id":1,"kind":"cas","expect":{"stock":8},"values":{"stock":4}}
        ]),
    )
    .unwrap_err();
    assert_eq!(rejected.status, 409);
    let after = batch(&mut db, &schema, json!([{"table":"Products","id":1,"kind":"exists"}])).unwrap();
    assert_eq!(after["results"][0]["exists"], true);
    let changed = batch(
        &mut db,
        &schema,
        json!([
            {"table":"Products","id":1,"kind":"versioned","expect":{"revision":0,"stock":8},"values":{"stock":7}},
            {"table":"Products","id":1,"kind":"conditional","expect":{"revision":1},"values":{"stock":6}}
        ]),
    )
    .unwrap();
    assert_eq!(changed["results"][0]["revision"], 1);
    assert_eq!(changed["results"][1]["stock"], 6);
    assert_eq!(
        batch(
            &mut db,
            &schema,
            json!([{"table":"Products","id":1,"kind":"versioned","expect":{"revision":0},"values":{"stock":5}}])
        )
        .unwrap_err()
        .status,
        409
    );
    let search = query(
        &mut db,
        &schema,
        &json!({"table":"Products","filter":{"stock":6},"project":["id","stock"],"order":["id"],"limit":1}),
    )
    .unwrap();
    assert_eq!(search["rows"][0]["stock"], 6);
    assert_eq!(search["total"], 1);
    let malicious =
        json!({"table":"Products","filter":{"stock\" OR 1=1 --":6},"project":["id"],"order":["id"],"limit":1});
    assert_eq!(query(&mut db, &schema, &malicious).unwrap_err().status, 400);
}

#[test]
fn nested_duplicate_json_fields_never_choose_a_last_write() {
    let (mut db, schema) = fixture();
    for body in [
        br#"{"operations":[{"table":"Products","id":1,"kind":"create","values":{"code":"Blue","code":"Green","stock":8,"revision":0}}]}"#.as_slice(),
        br#"{"table":"Products","filter":{"id":1,"id":2},"project":["id"],"order":["id"],"limit":1}"#.as_slice(),
    ] {
        let path = if body.starts_with(b"{\"operations\"") { "/batch" } else { "/query" };
        let error = handle(&mut db, &schema, &TABLES, &Method::Post, path, body, Principal::Anonymous).unwrap_err();
        assert_eq!(error.status, 400);
        assert!(error.message.contains("duplicate field"));
    }
    assert_eq!(
        batch(&mut db, &schema, json!([{"table":"Products","id":1,"kind":"exists"}])).unwrap()["results"][0]["exists"],
        false
    );
}

#[test]
fn owned_relational_rows_are_filtered_and_cursors_bind_principal() {
    static FIELDS: [Field; 2] = [
        Field {
            name: "owner_id",
            kind: Kind::Int { min: 0, max: 100 },
        },
        Field {
            name: "quantity",
            kind: Kind::Int { min: 0, max: 100 },
        },
    ];
    static OWNED_TABLES: [Table; 1] = [Table {
        name: "Owned",
        owner: Some(0),
        tenant: None,
        policies: &[],
        fields: &FIELDS,
        invariants: &[],
        transitions: &[],
    }];
    static OWNED_CATALOG: Catalog<'static> = Catalog {
        tables: &[TableSchema {
            name: "Owned",
            version: 1,
            uniques: &[],
            indexes: &[Key { fields: &["owner_id"] }],
            foreign_keys: &[],
        }],
    };
    static OWNED_APP: Application = test_application(&OWNED_TABLES, &OWNED_CATALOG);
    let schema = Schema::application(&OWNED_APP).unwrap();
    let mut connection = Connection::open_in_memory().unwrap();
    initialize(&mut connection, &schema).unwrap();
    let mut db = Some(connection);
    for (id, owner) in [(1, 1), (2, 2), (3, 1)] {
        let request =
            json!({"operations":[{"table":"Owned","id":id,"kind":"create","values":{"owner_id":owner,"quantity":4}}]});
        handle(
            &mut db,
            &schema,
            &OWNED_TABLES,
            &Method::Post,
            "/batch",
            request.to_string().as_bytes(),
            Principal::Subject(owner),
        )
        .unwrap();
    }
    let request = json!({"table":"Owned","filter":{},"project":["id","quantity"],"order":["id"],"limit":1});
    let first = handle(
        &mut db,
        &schema,
        &OWNED_TABLES,
        &Method::Post,
        "/query",
        request.to_string().as_bytes(),
        Principal::Subject(1),
    )
    .unwrap()
    .1;
    assert_eq!(first["total"], 2);
    assert_eq!(first["rows"][0]["id"], 1);
    let mut page = request.clone();
    page["cursor"] = first["cursor"].clone();
    assert_eq!(
        handle(
            &mut db,
            &schema,
            &OWNED_TABLES,
            &Method::Post,
            "/query",
            page.to_string().as_bytes(),
            Principal::Subject(2)
        )
        .unwrap_err()
        .status,
        400
    );
    assert_eq!(
        handle(
            &mut db,
            &schema,
            &OWNED_TABLES,
            &Method::Post,
            "/query",
            page.to_string().as_bytes(),
            Principal::Subject(1)
        )
        .unwrap()
        .1["rows"][0]["id"],
        3
    );
    let second = handle(
        &mut db,
        &schema,
        &OWNED_TABLES,
        &Method::Post,
        "/query",
        request.to_string().as_bytes(),
        Principal::Subject(2),
    )
    .unwrap()
    .1;
    assert_eq!(second["total"], 1);
    assert_eq!(second["rows"][0]["id"], 2);
    let deletion = json!({"operations":[{"table":"Owned","id":3,"kind":"delete"}]});
    handle(
        &mut db,
        &schema,
        &OWNED_TABLES,
        &Method::Post,
        "/batch",
        deletion.to_string().as_bytes(),
        Principal::Subject(1),
    )
    .unwrap();
    let error = handle(
        &mut db,
        &schema,
        &OWNED_TABLES,
        &Method::Post,
        "/query",
        page.to_string().as_bytes(),
        Principal::Subject(1),
    )
    .unwrap_err();
    assert_eq!(error.code, "snapshot_stale");
}

#[test]
fn keyed_reads_create_if_absent_upsert_replace_and_patch_have_distinct_contracts() {
    let (mut db, schema) = fixture();
    let missing = batch(&mut db, &schema, json!([{"table":"Products","id":4,"kind":"get"}])).unwrap();
    assert_eq!(missing["results"][0], json!({"found":false,"row":null}));
    let fresh =
        json!({"table":"Products","id":4,"kind":"create_if_absent","values":{"code":"Red","stock":6,"revision":0}});
    assert_eq!(
        batch(&mut db, &schema, json!([fresh.clone()])).unwrap()["results"][0]["created"],
        true
    );
    assert_eq!(
        batch(&mut db, &schema, json!([fresh])).unwrap()["results"][0]["created"],
        false
    );
    assert_eq!(
        batch(
            &mut db,
            &schema,
            json!([
                {"table":"Products","id":4,"kind":"create_if_absent","values":{"code":"Red","stock":7,"revision":0}}
            ])
        )
        .unwrap_err()
        .status,
        409
    );
    let updated = batch(
        &mut db,
        &schema,
        json!([
            {"table":"Products","id":4,"kind":"patch","values":{"stock":4}},
            {"table":"Products","id":4,"kind":"replace","values":{"code":"Red","stock":5,"revision":0}},
            {"table":"Products","id":5,"kind":"upsert","values":{"code":"Green","stock":8,"revision":0}}
        ]),
    )
    .unwrap();
    assert_eq!(updated["results"][0]["stock"], 4);
    assert_eq!(updated["results"][1]["stock"], 5);
    assert_eq!(updated["results"][2]["stock"], 8);
    assert_eq!(
        batch(
            &mut db,
            &schema,
            json!([
                {"table":"Products","id":4,"kind":"upsert","values":{"code":"Red","stock":2,"revision":0}}
            ])
        )
        .unwrap()["results"][0]["stock"],
        2
    );
    assert_eq!(
        batch(
            &mut db,
            &schema,
            json!([
                {"table":"Products","id":4,"kind":"get"}
            ])
        )
        .unwrap()["results"][0],
        json!({"found":true,"row":{"id":4,"code":"Red","stock":2,"revision":0}})
    );
}

#[test]
fn composite_unique_and_foreign_key_are_enforced_by_native_sqlite() {
    static P_FIELDS: [Field; 2] = [
        Field {
            name: "region",
            kind: Kind::Int { min: 0, max: 10 },
        },
        Field {
            name: "slot",
            kind: Kind::Int { min: 0, max: 10 },
        },
    ];
    static C_FIELDS: [Field; 2] = [
        Field {
            name: "region",
            kind: Kind::Int { min: 0, max: 10 },
        },
        Field {
            name: "slot",
            kind: Kind::Int { min: 0, max: 10 },
        },
    ];
    static TABLES: [Table; 2] = [
        Table {
            name: "Pairs",
            owner: None,
            tenant: None,
            policies: &[],
            fields: &P_FIELDS,
            invariants: &[],
            transitions: &[],
        },
        Table {
            name: "References",
            owner: None,
            tenant: None,
            policies: &[],
            fields: &C_FIELDS,
            invariants: &[],
            transitions: &[],
        },
    ];
    static CATALOG: Catalog<'static> = Catalog {
        tables: &[
            TableSchema {
                name: "Pairs",
                version: 2,
                uniques: &[Key {
                    fields: &["region", "slot"],
                }],
                indexes: &[],
                foreign_keys: &[],
            },
            TableSchema {
                name: "References",
                version: 2,
                uniques: &[],
                indexes: &[],
                foreign_keys: &[ForeignKey {
                    fields: &["region", "slot"],
                    target: "Pairs",
                    target_fields: &["region", "slot"],
                }],
            },
        ],
    };
    static PAIRS_APP: Application = test_application(&TABLES, &CATALOG);
    let schema = Schema::application(&PAIRS_APP).unwrap();
    let mut db = Connection::open_in_memory().unwrap();
    db.execute_batch("PRAGMA foreign_keys = ON").unwrap();
    initialize(&mut db, &schema).unwrap();
    let mut db = Some(db);
    let request = |operations: Value| json!({"operations":operations}).to_string();
    let write = |db: &mut Option<Connection>, operations: Value| {
        let body = request(operations);
        handle(
            db,
            &schema,
            &TABLES,
            &Method::Post,
            "/batch",
            body.as_bytes(),
            Principal::Anonymous,
        )
    };
    write(
        &mut db,
        json!([{"table":"Pairs","id":1,"kind":"create","values":{"region":2,"slot":3}}]),
    )
    .unwrap();
    assert_eq!(
        write(
            &mut db,
            json!([{"table":"Pairs","id":2,"kind":"create","values":{"region":2,"slot":3}}])
        )
        .unwrap_err()
        .status,
        409
    );
    assert_eq!(
        write(
            &mut db,
            json!([{"table":"References","id":5,"kind":"create","values":{"region":2,"slot":4}}])
        )
        .unwrap_err()
        .status,
        409
    );
    write(
        &mut db,
        json!([{"table":"References","id":5,"kind":"create","values":{"region":2,"slot":3}}]),
    )
    .unwrap();
    assert_eq!(
        write(&mut db, json!([{"table":"Pairs","id":1,"kind":"delete"}]))
            .unwrap_err()
            .status,
        409
    );
    let check: i64 = db
        .as_ref()
        .unwrap()
        .query_row("SELECT count(*) FROM \"References\" WHERE id=5", [], |row| row.get(0))
        .unwrap();
    assert_eq!(check, 1);
}

#[test]
fn changed_row_policy_revokes_frozen_aggregate_before_any_page_is_returned() {
    // Integrates with Policy and live authorize_access after parent merge.
    static FIELDS: [Field; 2] = [
        Field {
            name: "owner_id",
            kind: Kind::Int { min: 0, max: 100 },
        },
        Field {
            name: "eligible",
            kind: Kind::Int { min: 0, max: 1 },
        },
    ];
    static POLICIES: [Policy; 2] = [
        Policy {
            action: "read",
            role: 0,
            attribute: Some((1, 1)),
        },
        Policy {
            action: "write",
            role: 0,
            attribute: None,
        },
    ];
    static TABLES: [Table; 1] = [Table {
        name: "PolicyRows",
        owner: Some(0),
        tenant: None,
        policies: &POLICIES,
        fields: &FIELDS,
        invariants: &[],
        transitions: &[],
    }];
    static CATALOG: Catalog<'static> = Catalog {
        tables: &[TableSchema {
            name: "PolicyRows",
            version: 2,
            uniques: &[],
            indexes: &[],
            foreign_keys: &[],
        }],
    };
    static POLICY_APP: Application = test_application(&TABLES, &CATALOG);
    let schema = Schema::application(&POLICY_APP).unwrap();
    let mut connection = Connection::open_in_memory().unwrap();
    initialize(&mut connection, &schema).unwrap();
    let mut db = Some(connection);
    let subject = Principal::Subject(7);
    let mut call = |path: &str, input: Value| {
        handle(
            &mut db,
            &schema,
            &TABLES,
            &Method::Post,
            path,
            input.to_string().as_bytes(),
            subject,
        )
    };
    call(
        "/batch",
        json!({"operations":[
            {"table":"PolicyRows","id":1,"kind":"create","values":{"owner_id":7,"eligible":1}},
            {"table":"PolicyRows","id":2,"kind":"create","values":{"owner_id":7,"eligible":1}}
        ]}),
    )
    .unwrap();
    let request = json!({"table":"PolicyRows","filter":{},"project":["id","eligible"],"order":["id"],"limit":1,"aggregate":{"op":"count"}});
    let first = call("/query", request.clone()).unwrap().1;
    assert_eq!(first["aggregate"], 2);
    call(
        "/batch",
        json!({"operations":[
            {"table":"PolicyRows","id":2,"kind":"patch","values":{"eligible":0}}
        ]}),
    )
    .unwrap();
    let mut continuation = request;
    continuation["cursor"] = first["cursor"].clone();
    let denied = call("/query", continuation).unwrap_err();
    assert_eq!(denied.status, 403);
}
