use super::*;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT: AtomicU64 = AtomicU64::new(0);
static EXPORT_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn json_string(value: &str) -> String {
    use std::fmt::Write as _;
    let mut encoded = String::with_capacity(value.len() + 2);
    encoded.push('"');
    for ch in value.chars() {
        match ch {
            '"' => encoded.push_str("\\\""),
            '\\' => encoded.push_str("\\\\"),
            '\n' => encoded.push_str("\\n"),
            '\r' => encoded.push_str("\\r"),
            '\t' => encoded.push_str("\\t"),
            ch if ch < ' ' => write!(encoded, "\\u{:04x}", ch as u32).unwrap(),
            ch => encoded.push(ch),
        }
    }
    encoded.push('"');
    encoded
}

#[track_caller]
fn export_case(source: &str, result: &Result<(), String>) {
    use std::io::Write as _;
    let Some(path) = std::env::var_os("RAL_EXPORT_VERIFIER_CASES") else {
        return;
    };
    let location = std::panic::Location::caller();
    let thread = std::thread::current();
    let diagnostic = result
        .as_ref()
        .err()
        .map_or_else(|| "null".to_owned(), |s| json_string(s));
    let record = format!(
        "{{\"source\":{},\"expected_accept\":{},\"diagnostic\":{},\"test\":{},\"file\":{},\"line\":{}}}\n",
        json_string(source),
        result.is_ok(),
        diagnostic,
        json_string(thread.name().unwrap_or("unnamed")),
        json_string(location.file()),
        location.line(),
    );
    let _guard = EXPORT_LOCK.lock().expect("verifier corpus export lock poisoned");
    let mut file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .expect("opening verifier corpus export");
    file.write_all(record.as_bytes())
        .expect("writing verifier corpus export");
}

#[track_caller]
fn verify(source: &str) -> Result<(), String> {
    let result = (|| {
        let program = crate::parser::parse(source)?;
        let directory = std::env::temp_dir().join(format!(
            "ral-verifier-tests-{}-{}-{}",
            std::process::id(),
            SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        check(&program, &directory, None)
    })();
    export_case(source, &result);
    result
}

#[track_caller]
fn rejects(source: &str) {
    verify(source).expect_err("invalid program was admitted");
}

#[test]
fn outbound_clients_have_closed_typed_request_and_response_schemas() {
    let base = "type N = Int[0, 10]; ";
    let accepted = "client Remote { host: private.test; port: 443; timeout: 200; tls: true; path: /count; method: POST; request { amount: N; } response { count: N; } permit role 3; }";
    verify(&format!("{base}{accepted}")).unwrap();
    rejects(&format!("{base}client Remote {{ host: private.test; port: 443; tls: true; path: /count; method: GET; request {{ amount: N; }} response {{ count: N; }} permit role 3; }}"));
    rejects(&format!("{base}client Remote {{ host: private.test; port: 443; tls: true; path: /count; method: POST; request {{ amount: N; }} response {{ count: Missing; }} permit role 3; }}"));
    rejects(&format!("{base}client Remote {{ host: private.test; port: 443; tls: true; path: /count; method: POST; request {{ amount: N; amount: N; }} response {{ count: N; }} permit role 3; }}"));
    rejects(&format!("{base}client Remote {{ host: private.test; port: 443; tls: true; path: /count; method: POST; request {{ amount: N; }} response {{ count: N; }} }}"));
    rejects(&format!("{base}client Remote {{ host: private.test; port: 443; timeout: 0; tls: true; path: /count; method: POST; request {{ amount: N; }} response {{ count: N; }} permit role 3; }}"));
}

#[test]
fn typed_client_fields_preserve_wire_admission_boundaries() {
    let types = "type N = Int[0, 10]; variant Status { Good, Bad(N) } \
                 record Receipt { count: N; status: Status; } \
                 type Key = Secret[16]; type Bag = Seq[N, 2]; ";
    let client = "client Remote { host: private.test; port: 443; timeout: 200; \
                  tls: true; path: /count; method: POST; \
                  request { value: INPUT; } response { value: OUTPUT; } permit role 3; }";
    verify(&format!(
        "{types}{}",
        client.replace("INPUT", "Receipt").replace("OUTPUT", "Receipt")
    ))
    .unwrap();
    for forbidden in ["Key", "Bag"] {
        rejects(&format!(
            "{types}{}",
            client.replace("INPUT", forbidden).replace("OUTPUT", "Receipt")
        ));
        rejects(&format!(
            "{types}{}",
            client.replace("INPUT", "Receipt").replace("OUTPUT", forbidden)
        ));
    }
}
const RESERVE: &str = r#"
type Quantity = Int[0, 1000000];
enum Status { Open, Closed }
fn remaining(x: Quantity, y: Quantity) -> Quantity {
    if x >= y { x - y } else { 0 }
}
table Inventory {
    stock: Quantity;
    reserved: Quantity;
    total: Quantity;
    status: Status;
    invariant conservation: row.stock + row.reserved == row.total;
    transition reserve(q: Quantity) {
        require positive: q > 0;
        require open: row.status == Status.Open;
        require enough: row.stock >= q;
        set stock = remaining(row.stock, q);
        set reserved = row.reserved + q;
    }
}
"#;

const OWNED_RESERVE: &str = r#"
type Owner = Int[0, 10];
type Units = Int[0, 10];
table Inventory {
    stock: Units;
    owner_id: Owner;
    reserved: Units;
    owned by owner_id;
    invariant conservation: row.stock + row.reserved == 10;
    keyed transition reserve(q: Units) {
        require positive: q > 0;
        require enough: row.stock >= q;
        set stock = row.stock - q;
        set reserved = row.reserved + q;
    }
}
"#;

#[test]
fn owned_tables_preserve_full_static_obligations() {
    verify(OWNED_RESERVE).unwrap();
    rejects(&OWNED_RESERVE.replace("require enough: row.stock >= q;", ""));
    rejects(&OWNED_RESERVE.replace("set reserved = row.reserved + q;", ""));
    verify("type Owner = Int[0, 9223372036854775807]; table T { owned by owner_id; owner_id: Owner; }").unwrap();
}

#[test]
fn ownership_field_must_exist_and_have_nonnegative_int_domain() {
    for source in [
        "type Owner = Int[0, 10]; table T { value: Owner; owned by owner_id; }",
        "table T { owner_id: Bool; owned by owner_id; }",
        "enum Owner { Alice, Bob } table T { owner_id: Owner; owned by owner_id; }",
        "type Owner = Int[-1, 10]; table T { owner_id: Owner; owned by owner_id; }",
        "type Owner = Int[-10, -1]; table T { owner_id: Owner; owned by owner_id; }",
    ] {
        rejects(source);
    }
    rejects("table T { owner_id: Missing; owned by owner_id; }");
}

#[test]
fn ownership_field_cannot_be_assigned_even_to_itself() {
    for modifier in ["", "keyed "] {
        for value in ["row.owner_id", "0", "row.owner_id + 0"] {
            let source = OWNED_RESERVE
                .replace(
                    "    keyed transition reserve",
                    &format!("    {modifier}transition reserve"),
                )
                .replace(
                    "set reserved = row.reserved + q;",
                    &format!("set reserved = row.reserved + q;\n        set owner_id = {value};"),
                );
            rejects(&source);
        }
    }
}

#[test]
fn direct_ast_cannot_bypass_ownership_field_validation() {
    let mut program = crate::parser::parse(OWNED_RESERVE).unwrap();
    program.tables[0].owner = Some("not_declared".to_owned());
    let directory = std::env::temp_dir().join("ral-unknown-owner-unused");
    check(&program, &directory, None).expect_err("unknown AST owner was admitted");
}

#[test]
fn tenant_and_policy_declarations_fail_closed_before_native_lowering() {
    let source = r#"
        type Tenant = Int[0, 20];
        type Owner = Int[0, 20];
        table Inventory {
            tenant_id: Tenant; owner_id: Owner;
            tenant by tenant_id; owned by owner_id;
            permit read role 1 when tenant_id = 10;
            permit write role 1;
        }
    "#;
    verify(source).unwrap();
    rejects(&source.replace("tenant by tenant_id", "tenant by missing"));
    rejects(&source.replace("tenant_id: Tenant", "tenant_id: Bool"));
    rejects(&source.replace("permit read role 1", "permit read role -1"));
    rejects(&source.replace("when tenant_id = 10", "when missing = 10"));
    rejects(&source.replace("when tenant_id = 10", "when tenant_id = 21"));
    rejects(
        &source
            .replace("permit read role 1 when tenant_id = 10;", "permit read role 1;")
            .replace(
                "owned by owner_id;",
                "transition escape() { set tenant_id = 1; } owned by owner_id;",
            ),
    );
    rejects("type Tenant = Int[0, 20]; table T { tenant_id: Tenant; tenant by tenant_id; }");
    rejects(&source.replace("table Inventory", "table ral"));
}

#[test]
fn proves_generic_reservation_and_simultaneous_update() {
    verify(RESERVE).unwrap();
    verify(
        r#"
        type N = Int[0, 100];
        table Pair {
            x: N; y: N;
            invariant total: row.x + row.y == 100;
            transition swap() { set x = row.y; set y = row.x; }
        }
    "#,
    )
    .unwrap();
}

#[test]
fn keyed_transitions_preserve_normal_verification_obligations() {
    let keyed = RESERVE.replace("transition reserve", "keyed transition reserve");
    verify(&keyed).unwrap();
    for invalid in [
        keyed
            .replace("require enough: row.stock >= q;", "")
            .replace("remaining(row.stock, q)", "row.stock - q"),
        keyed.replace("set reserved = row.reserved + q;", ""),
        keyed.replace("require positive: q > 0;", "require positive: q < 0;"),
        keyed.replace("set stock = remaining(row.stock, q);", "set stock = true;"),
        keyed.replace("set stock = remaining(row.stock, q);", "set stock = send(q);"),
    ] {
        assert!(verify(&invalid).is_err(), "invalid keyed transition admitted");
    }
}

#[test]
fn keyed_counter_rejects_unsafe_arithmetic_before_native_lowering() {
    let source = include_str!("../../examples/keyed-counter.ral");
    verify(source).unwrap();
    rejects(&source.replace("    require room: delta <= 1000000 - row.value;\n", ""));
    rejects(
        r#"
        type Count = Int[0, 9223372036854775807];
        table Counter {
            value: Count;
            keyed transition add(delta: Count) {
                require room: delta <= 9223372036854775807 - row.value;
                set value = (row.value + delta) + 1;
            }
        }
    "#,
    );
}

#[test]
fn internal_ledger_name_is_reserved_with_or_without_keyed_transitions() {
    for table in [
        "ral_internal_operations",
        "RAL_INTERNAL_OPERATIONS",
        "Ral_Internal_Operations",
        "ral_internal_audit",
        "RAL_INTERNAL_AUDIT",
        "ral_internal_operations_extra",
    ] {
        for modifier in ["", "keyed "] {
            let source = format!(
                r#"
                type N = Int[0, 10];
                table {table} {{
                    value: N;
                    {modifier}transition apply() {{ set value = 0; }}
                }}
            "#
            );
            assert!(verify(&source).is_err(), "internal table name admitted: {table}");
        }
    }
}

#[test]
fn overselling_and_broken_conservation_keep_sat_witness() {
    rejects(
        &RESERVE
            .replace("require enough: row.stock >= q;", "")
            .replace("remaining(row.stock, q)", "row.stock - q"),
    );
    rejects(&RESERVE.replace("set reserved = row.reserved + q;", ""));
}

#[test]
fn rejects_overflow_even_when_final_result_is_in_range() {
    rejects(
        r#"
        type N = Int[0, 9223372036854775807];
        fn cancel(x: N) -> N { (x + 1) - 1 }
    "#,
    );
    rejects(
        r#"
        type N = Int[-9223372036854775808, 9223372036854775807];
        fn negate(x: N) -> N { -x }
    "#,
    );
}

#[test]
fn minimum_literal_and_branch_sensitive_arithmetic_are_safe() {
    verify(
        r#"
        type N = Int[-9223372036854775808, 9223372036854775807];
        fn minimum() -> N { -9223372036854775808 }
        fn saturating(x: N) -> N {
            if x < 9223372036854775807 { x + 1 } else { x }
        }
        fn safe_negation(x: N) -> N {
            if x == -9223372036854775808 { 0 } else { -x }
        }
        fn safe_and(x: N) -> Bool { x < 9223372036854775807 && x + 1 > x }
        fn safe_or(x: N) -> Bool { x == 9223372036854775807 || x + 1 > x }
    "#,
    )
    .unwrap();
}

#[test]
fn rejects_cross_nominal_operations_even_under_literal_context() {
    for expression in ["a + b", "a + (b + 0)", "(if true { a } else { 0 }) + b"] {
        rejects(&format!(
            r#"
            type A = Int[0, 10]; type B = Int[0, 10];
            fn wrong(a: A, b: B) -> A {{ {expression} }}
        "#
        ));
    }
    rejects(
        r#"
        type A = Int[0, 10]; type B = Int[0, 10];
        fn wrong(a: A, b: B) -> Bool { a == b }
    "#,
    );
}

#[test]
fn bool_enum_and_nonlinear_arithmetic_are_rejected() {
    rejects("fn wrong(x: Bool) -> Bool { x + x }");
    rejects("enum E { A, B } fn wrong(x: E) -> E { x + x }");
    rejects("enum E { A, B } fn wrong(x: E) -> Bool { x < E.B }");
    rejects("enum E { A, B } fn wrong() -> E { 0 }");
    rejects("type N = Int[0, 10]; fn wrong(x: N) -> N { x * x }");
    verify("type N = Int[-10, 10]; fn flip(x: N) -> N { x * -1 }").unwrap();
}

#[test]
fn effects_row_access_and_recursion_are_rejected() {
    rejects("type N = Int[0, 10]; fn wrong(x: N) -> N { send(x) }");
    rejects("type N = Int[0, 10]; fn wrong(x: N) -> N { row.x }");
    rejects("type N = Int[0, 10]; fn wrong(x: N) -> N { wrong(x) }");
    rejects(
        r#"
        type N = Int[0, 10];
        fn first(x: N) -> N { second(x) }
        fn second(x: N) -> N { first(x) }
    "#,
    );
}

#[test]
fn matches_are_exhaustive_and_nominal() {
    rejects("enum E { A, B } fn wrong(x: E) -> Bool { match x { E.A => true } }");
    rejects("enum E { A, B } fn wrong(x: E) -> Bool { match x { E.A => true, E.A => false, E.B => false } }");
    rejects("enum E { A } enum F { A } fn wrong(x: E) -> Bool { match x { F.A => true } }");
    verify(
        r#"
        enum E { A, B }
        type N = Int[0, 10];
        fn select(e: E, x: N) -> N {
            match e { E.A => x, E.B => if x > 0 { x - 1 } else { 0 } }
        }
    "#,
    )
    .unwrap();
}

#[test]
fn pure_sums_forward_match_and_shadow_across_nominal_domains() {
    verify(
        r#"
        type Units = Int[0, 10];
        enum Failure { Missing, Invalid }
        type Maybe = Option[Units];
        type Checked = Result[Units, Failure];
        type Flagged = Result[Bool, Units];
        fn forward(x: Maybe) -> Maybe { x }
        fn choose(x: Units) -> Maybe { if x == 0 { Maybe.None } else { Maybe.Some(x) } }
        fn inspect(x: Units) -> Checked {
            match forward(choose(x)) {
                Maybe.None => Checked.Err(Failure.Missing),
                Maybe.Some(x) => if x < 10 { Checked.Ok(x + 1) } else { Checked.Err(Failure.Invalid) }
            }
        }
        fn decode(x: Checked) -> Units {
            match x { Checked.Ok(value) => value, Checked.Err(error) =>
                match error { Failure.Missing => 0, Failure.Invalid => 10 } }
        }
        fn decide(flag: Bool, x: Units) -> Flagged {
            if flag { Flagged.Ok(flag) } else { Flagged.Err(x) }
        }
        fn bool_branch(flag: Flagged) -> Bool {
            match flag { Flagged.Ok(flag) => flag && true, Flagged.Err(x) => x > 0 }
        }
        fn nested(x: Maybe) -> Maybe {
            match x { Maybe.None => Maybe.Some(0), Maybe.Some(value) =>
                match choose(value) { Maybe.None => Maybe.None, Maybe.Some(value) => Maybe.Some(value) } }
        }
    "#,
    )
    .unwrap();
}

#[test]
fn sum_match_safety_is_branch_sensitive_but_constructor_bounds_are_mandatory() {
    verify(
        r#"
        type N = Int[0, 10];
        type Maybe = Option[N];
        fn safe(x: N) -> N {
            match (if x < 10 { Maybe.Some(x + 1) } else { Maybe.None }) {
                Maybe.Some(value) => value, Maybe.None => x
            }
        }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type N = Int[0, 10]; type Maybe = Option[N];
        fn ignored(x: N) -> N {
            match Maybe.Some(x + 1) { Maybe.None => 0, Maybe.Some(value) => 0 }
        }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10]; type Maybe = Option[N];
        fn ignored() -> N {
            match Maybe.Some(11) { Maybe.None => 0, Maybe.Some(value) => 0 }
        }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 9223372036854775807]; type Maybe = Option[N];
        fn ignored(x: N) -> N {
            match Maybe.Some(x + 1) { Maybe.None => 0, Maybe.Some(value) => 0 }
        }
    "#,
    );
    rejects(
        r#"
        type Wide = Int[0, 11]; type Narrow = Int[0, 10];
        type WideMaybe = Option[Wide]; type NarrowMaybe = Option[Narrow];
        fn wrong(x: Wide) -> NarrowMaybe { NarrowMaybe.Some(x) }
    "#,
    );
}

#[test]
fn sum_match_requires_exact_nominal_exhaustive_cases_and_local_bindings() {
    let prelude = "type N = Int[0, 10]; type Maybe = Option[N]; type Other = Option[N];";
    for body in [
        "match x { Maybe.None => 0 }",
        "match x { Maybe.None => 0, Maybe.None => 1, Maybe.Some(v) => v }",
        "match x { Other.None => 0, Other.Some(v) => v }",
        "match x { Maybe.None => 0, Maybe.Some => 1 }",
        "match x { Maybe.None(v) => 0, Maybe.Some(v) => v }",
        "match x { Maybe.None => v, Maybe.Some(v) => v }",
        "match x { Maybe.None => 0, Maybe.Some(v) => v } + v",
    ] {
        rejects(&format!("{prelude} fn wrong(x: Maybe) -> N {{ {body} }}"));
    }
    rejects(&format!("{prelude} fn wrong(x: Maybe) -> Maybe {{ x + x }}"));
    rejects(&format!("{prelude} fn wrong(x: Maybe) -> Bool {{ x == x }}"));
    rejects(&format!("{prelude} fn wrong(x: Maybe) -> N {{ x }}"));
    rejects(&format!("{prelude} fn wrong() -> Maybe {{ Maybe.Some }}"));
    rejects(&format!("{prelude} fn wrong() -> Maybe {{ Maybe.None(0) }}"));
    rejects(&format!(
        "{prelude} fn wrong(x: Maybe) -> Maybe {{ if true {{ x }} else {{ Other.None }} }}"
    ));
    rejects(&format!("{prelude} fn wrong(x: Maybe) -> Maybe {{ match x {{ Maybe.None => Maybe.None, Maybe.Some(v) => Other.Some(v) }} }}"));
    rejects(
        r#"
        enum A { Missing } enum B { Missing }
        type R = Result[Bool, A];
        fn wrong() -> R { R.Err(B.Missing) }
    "#,
    );
    rejects("type N = Int[0, 10]; type R = Result[N, Bool]; fn wrong() -> R { R.Ok }");
    rejects("type N = Int[0, 10]; type R = Result[N, Bool]; fn wrong() -> R { R.Err(0) }");
}

#[test]
fn nested_results_remain_nominal_and_are_handled_or_preserved() {
    verify(include_str!("../../examples/nested-result.ral")).unwrap();
    verify(
        r#"
        type N = Int[0, 10];
        enum Error { Missing }
        type Outcome = Result[N, Error];
        type MaybeOutcome = Option[Outcome];
        record Envelope {
            outcome: Outcome;
            optional: MaybeOutcome;
            invariant nested: match value.optional {
                MaybeOutcome.None => true,
                MaybeOutcome.Some(result) => match result {
                    Outcome.Ok(n) => n <= 10,
                    Outcome.Err(reason) => true
                }
            };
        }
        variant Command { Pending, Submitted(Envelope) }
        fn inspect(result: Outcome) -> N {
            match result { Outcome.Ok(n) => n, Outcome.Err(reason) => 0 }
        }
        fn decode(maybe: MaybeOutcome) -> N {
            match maybe { MaybeOutcome.None => 0, MaybeOutcome.Some(result) => inspect(result) }
        }
        fn forward(command: Command) -> Command {
            match command {
                Command.Pending => Command.Pending,
                Command.Submitted(envelope) => Command.Submitted(envelope)
            }
        }
        fn inspect_envelope(envelope: Envelope) -> N {
            if inspect(envelope.outcome) > 0 { decode(envelope.optional) } else { decode(envelope.optional) }
        }
    "#,
    )
    .unwrap();
}

#[test]
fn nested_results_cannot_be_dropped_in_functions_or_transitions() {
    let base = "type N = Int[0, 10]; enum Failure { Missing } \
        type Outcome = Result[N, Failure]; type Maybe = Option[Outcome]; \
        record Envelope { outcome: Outcome; optional: Maybe; } \
        variant Command { Pending, Submitted(Envelope) } ";
    for body in [
        "fn bad(envelope: Envelope) -> N { 0 }",
        "fn bad(envelope: Envelope) -> N { match envelope.outcome { Outcome.Ok(n) => n, Outcome.Err(e) => 0 } }",
        "fn bad(envelope: Envelope) -> Envelope { Envelope { outcome: Outcome.Err(Failure.Missing), optional: envelope.optional } }",
        "fn bad(maybe: Maybe) -> N { match maybe { Maybe.None => 0, Maybe.Some(result) => 0 } }",
        "fn bad(command: Command) -> Command { match command { Command.Pending => Command.Pending, Command.Submitted(envelope) => Command.Pending } }",
        "fn bad(envelope: Envelope, other: Outcome) -> N { match other { Outcome.Ok(n) => n, Outcome.Err(e) => 0 } }",
        "fn bad(envelope: Envelope) -> Bool { false && match envelope.outcome { Outcome.Ok(n) => true, Outcome.Err(e) => false } }",
        "table T { value: N; command: Command; transition ignore(incoming: Command) { set value = 0; } }",
    ] {
        verify(&format!("{base}{body}")).expect_err(body);
    }
    let nested = "type N = Int[0, 10]; type Inner = Result[N, N]; \
        type Outer = Result[N, Inner]; ";
    verify(&format!(
        "{nested} fn bad(x: Outer) -> N {{ \
        match x {{ Outer.Ok(n) => n, Outer.Err(inner) => 0 }} \
    }}"
    ))
    .expect_err("an Err payload may itself contain a mandatory Result");
    rejects(&format!("{base} record Loop {{ next: Loop; }}"));
    rejects(&format!("{base} type Circular = Option[Circular];"));
    rejects("type N = Int[0, 10]; variant Cycle { Wrapped(Cycle), Empty }");
    rejects("type Key = Secret[16]; record Credentials { value: Key; }");
    rejects("type N = Int[0, 10]; type Bag = Seq[N, 2]; type MaybeBag = Option[Bag];");
    rejects(&format!(
        "{base} record Mixed {{ id: N; outcome: Outcome; }} \
        fn wrong(envelope: Envelope) -> Mixed {{ Mixed {{ id: envelope.outcome, outcome: Outcome.Ok(0) }} }}"
    ));
    rejects(
        "type OrderId = Int[0, 10]; type Usd = Int[0, 10]; \
        record Mixed { id: OrderId; amount: Usd; } \
        fn wrong(x: Mixed) -> Mixed { Mixed { id: x.amount, amount: x.id } }",
    );
}

#[test]
fn ordinary_results_follow_values_through_pure_calls_and_sum_cases() {
    let base = r#"
        type N = Int[0, 10];
        type Outcome = Result[N, N];
        type MaybeOutcome = Option[Outcome];
        record Envelope { outcome: Outcome; count: N; }
        variant Parcel { Empty, Full(Envelope) }
        fn wrap(incoming: Outcome) -> Envelope {
            Envelope { outcome: incoming, count: 0 }
        }
        fn identity(envelope: Envelope) -> Envelope { envelope }
        fn fresh() -> Envelope {
            Envelope { outcome: Outcome.Err(3), count: 0 }
        }
        fn inspect(incoming: Outcome) -> N {
            match incoming { Outcome.Ok(n) => n, Outcome.Err(error) => 0 }
        }
    "#;
    verify(&format!(
        "{base}{}",
        r#"
        fn handled(incoming: Outcome) -> N { inspect(identity(wrap(incoming)).outcome) }
        fn handled_fresh() -> N { inspect(fresh().outcome) }
        fn returned(incoming: Outcome) -> Envelope { identity(wrap(incoming)) }
        fn ensured() -> N {
            ensure observed: inspect(fresh().outcome) >= 0;
            0
        }
        fn reconstructed(incoming: Outcome) -> Outcome {
            match incoming {
                Outcome.Ok(n) => Outcome.Ok(n),
                Outcome.Err(error) => Outcome.Err(error)
            }
        }
        fn no_payload(maybe: MaybeOutcome) -> N {
            match maybe {
                MaybeOutcome.None => 0,
                MaybeOutcome.Some(result) => inspect(result)
            }
        }
        fn nested(parcel: Parcel) -> Parcel {
            match parcel {
                Parcel.Empty => Parcel.Empty,
                Parcel.Full(envelope) => Parcel.Full(identity(envelope))
            }
        }
        fn guarded(incoming: Outcome) -> N {
            require observed: match incoming {
                Outcome.Ok(n) => true, Outcome.Err(error) => true
            };
            0
        }
        table T {
            count: N;
            transition consume(incoming: Outcome) {
                require observed: match incoming {
                    Outcome.Ok(n) => true, Outcome.Err(error) => true
                };
                set count = 0;
            }
        }
    "#
    ))
    .unwrap();

    for bad in [
        "fn discard(incoming: Outcome) -> N { wrap(incoming).count }",
        "fn discard_nested(incoming: Outcome) -> N { identity(wrap(incoming)).count }",
        "fn discard_fresh() -> N { fresh().count }",
        "fn discard_constructor() -> N { Envelope { outcome: Outcome.Err(3), count: 0 }.count }",
        "fn wrong_field(envelope: Envelope) -> N { envelope.count }",
        "fn wrong_arm(maybe: MaybeOutcome) -> N { match maybe { MaybeOutcome.None => 0, MaybeOutcome.Some(result) => 0 } }",
        "fn only_short_circuit(incoming: Outcome) -> Bool { false && inspect(incoming) > 0 }",
        "fn ignored_eager(incoming: Outcome) -> N { wrap(incoming).count + fresh().count }",
        "fn guarded_short_circuit(flag: Bool, incoming: Outcome) -> N { if flag && inspect(incoming) > 0 { 0 } else { 0 } }",
        "fn call_wrong_argument(incoming: Outcome) -> N { inspect(Outcome.Ok(0)) + wrap(incoming).count }",
        "fn ensure_drop() -> N { ensure invalid: fresh().count == 0; 0 }",
        "table T { count: N; transition discard(incoming: Outcome) { set count = wrap(incoming).count; } }",
        "table T { count: N; transition discard_fresh() { set count = fresh().count; } }",
    ] {
        rejects(&format!("{base}{bad}"));
    }
}

#[test]
fn sums_reject_unknown_recursive_types_and_recursive_functions() {
    rejects("type Maybe = Option[Missing];");
    rejects("type M = Option[M];");
    rejects("type M = Result[Bool, M];");
    rejects(
        r#"
        type N = Int[0, 10]; type M = Option[N];
        fn recurse(x: N) -> N {
            match M.Some(recurse(x)) { M.None => 0, M.Some(v) => v }
        }
    "#,
    );
}

#[test]
fn result_bool_binder_and_integer_payload_obligations_use_distinct_sorts() {
    verify(
        r#"
        type N = Int[0, 9223372036854775807];
        type Flag = Result[Bool, N];
        fn tautology(flag: Flag) -> Bool {
            match flag {
                Flag.Ok(bit) => bit || !bit,
                Flag.Err(number) => number >= 0
            }
        }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type N = Int[0, 9223372036854775807];
        type Flag = Result[Bool, N];
        fn wrong(flag: Flag) -> Bool {
            match flag {
                Flag.Ok(bit) => bit,
                Flag.Err(number) => number + 1 > number
            }
        }
    "#,
    );
}

#[test]
fn sum_paths_do_not_weaken_scalar_table_invariant_proofs() {
    verify(
        r#"
        type N = Int[0, 10]; type Maybe = Option[N];
        fn maybe(x: N) -> Maybe { Maybe.Some(x) }
        fn recover(x: Maybe) -> N { match x { Maybe.None => 0, Maybe.Some(v) => v } }
        table T {
            x: N;
            invariant bounded: recover(maybe(row.x)) <= 10;
            transition update(q: N) {
                require enough: row.x >= q;
                set x = recover(maybe(row.x - q));
            }
        }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type N = Int[0, 10]; type Maybe = Option[N];
        fn maybe(x: N) -> Maybe { Maybe.Some(x) }
        fn recover(x: Maybe) -> N { match x { Maybe.None => 0, Maybe.Some(v) => v } }
        table T {
            x: N;
            invariant bounded: row.x <= 10;
            transition update(q: N) {
                set x = recover(maybe(row.x - q));
            }
        }
    "#,
    );
}

#[test]
fn impossible_table_and_guard_domains_are_rejected() {
    rejects("type N = Int[0, 10]; table T { x: N; invariant impossible: row.x < 0; }");
    rejects("type N = Int[0, 10]; table T { x: N; transition t(q: N) { require impossible: q < 0; } }");
    rejects("type N = Int[10, 0];");
}

#[test]
fn invariants_cannot_prove_their_own_safety_or_read_transition_params() {
    rejects(
        r#"
        type N = Int[0, 9223372036854775807];
        table T { x: N; invariant unsafe_rule: row.x + 1 > row.x; }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10];
        table T { x: N; invariant wrong: row.x == q; transition t(q: N) {} }
    "#,
    );
}

#[test]
fn guards_use_only_preceding_guards() {
    let source = r#"
        type N = Int[0, 9223372036854775807];
        table T {
            x: N;
            transition t() {
                require before: row.x < 9223372036854775807;
                require after: row.x + 1 > row.x;
                set x = row.x + 1;
            }
        }
    "#;
    verify(source).unwrap();
    rejects(&source.replace(
        "require before: row.x < 9223372036854775807;\n                require after: row.x + 1 > row.x;",
        "require after: row.x + 1 > row.x;\n                require before: row.x < 9223372036854775807;",
    ));
}

#[test]
fn checks_function_argument_and_result_ranges() {
    rejects(
        r#"
        type N = Int[0, 10];
        fn identity(x: N) -> N { x }
        fn wrong(x: N) -> N { identity(x + 1) }
    "#,
    );
    rejects("type N = Int[0, 10]; fn wrong(x: N) -> N { x + 1 }");
    verify(
        r#"
        type N = Int[0, 10];
        fn identity(x: N) -> N { x }
        fn guarded(x: N) -> N { if x < 10 { identity(x + 1) } else { x } }
    "#,
    )
    .unwrap();
}

#[test]
fn duplicate_and_sqlite_case_collisions_are_rejected() {
    for source in [
        "type N = Int[0, 10]; type N = Int[0, 10];",
        "type N = Int[0, 10]; table T { x: N; X: N; }",
        "type N = Int[0, 10]; table T { ID: N; }",
        "table T {} table t {}",
        "table Sqlite_internal {}",
        "type N = Int[0, 10]; fn f(x: N, x: N) -> N { x }",
        "enum E { A, A }",
        "table T { invariant p: true; invariant p: true; }",
        "table T { transition t() {} transition t() {} }",
        "table T { transition t() { require p: true; require p: true; } }",
        "type N = Int[0, 10]; table T { x: N; transition t() { set x = 0; set x = 1; } }",
    ] {
        rejects(source);
    }
}

#[test]
fn malformed_ast_identifiers_cannot_bypass_parser_validation() {
    let program = Program {
        types: vec![TypeDecl {
            name: "bad;name".to_owned(),
            shape: TypeShape::Range { min: 0, max: 1 },
            line: 1,
        }],
        functions: vec![],
        tables: vec![],
        queries: vec![],
        coordinators: vec![],
        streams: vec![],
        collections: vec![],
        transactions: vec![],
        routes: vec![],
        clients: vec![],
        queues: vec![],
        jobs: vec![],
        stores: vec![],
        evolutions: vec![],
        retentions: vec![],
        crypto: vec![],
    };
    check(&program, &std::env::temp_dir().join("ral-invalid-name-unused"), None)
        .expect_err("invalid AST identifier was admitted");
}

#[test]
fn direct_ast_sum_binders_cannot_bypass_identifier_rules() {
    let source = "type N = Int[0, 10]; type M = Option[N]; fn use(x: M) -> N { match x { M.None => 0, M.Some(value) => value } }";
    for name in ["row", "_", "Option", "Result", "bad;name"] {
        let mut program = crate::parser::parse(source).unwrap();
        let ExprKind::Match { arms, .. } = &mut program.functions[0].body.kind else {
            unreachable!()
        };
        arms[1].binding = Some(name.to_owned());
        check(
            &program,
            &std::env::temp_dir().join("ral-invalid-sum-binder-unused"),
            None,
        )
        .expect_err("invalid AST match binder was admitted");
    }
}

#[test]
fn ensured_transition_and_transaction_prove_simultaneous_outputs() {
    let source = include_str!("../../examples/ensured-transfer.ral");
    verify(source).unwrap();
    // An absent assignment retains the old value, not the value claimed in an ensure.
    let bad_credit = source.replace("set balance = row.balance + amount;", "set balance = row.balance;");
    let error = verify(&bad_credit).unwrap_err();
    assert!(error.contains("Account.credit postcondition credited"), "{error}");
    let bad_unchanged = source.replace("after.row.active == row.active", "after.row.active != row.active");
    let error = verify(&bad_unchanged).unwrap_err();
    assert!(error.contains("Account.credit postcondition same_status"), "{error}");
    let bad_transfer = source.replace(
        "set source.balance = source.balance - amount;",
        "set source.balance = source.balance;",
    );
    let error = verify(&bad_transfer).unwrap_err();
    assert!(
        error.contains("transaction transfer postcondition conserved"),
        "{error}"
    );

    // Keying changes replay semantics, not the obligation on a fresh output.
    verify(
        &source
            .replace("transition credit(", "keyed transition credit(")
            .replace("transaction transfer(", "keyed transaction transfer("),
    )
    .unwrap();

    for bad in [
        source.replace("after.row.balance", "after.row.missing"),
        source.replace("after.source.balance", "after.unknown.balance"),
        source.replace("after.row.active == row.active", "after.row.active == 1"),
        source.replace("require room: row.balance + amount <= 100;", "require room: after.row.balance <= 100;"),
        source.replace("set balance = row.balance + amount;", "set balance = after.row.balance;"),
        source.replace("transition credit(amount: Funds)", "transition credit(after: Funds, amount: Funds)"),
        source.replace("source: Account", "after: Account"),
        source.replace("ensure conserved: after.source.balance + after.destination.balance == source.balance + destination.balance;",
            "ensure conserved: after.source.balance + after.destination.balance == source.balance + destination.balance; require late: true;"),
        source.replace("ensure credited: after.row.balance == row.balance + amount;",
            "ensure room: after.row.balance == row.balance + amount;"),
    ] {
        rejects(&bad);
    }
    // A parameter named `after` without any operation postcondition remains legal.
    verify(
        "type N = Int[0, 5]; table T { balance: N;
        transition t(after: N) { set balance = after; } }",
    )
    .unwrap();
    verify(
        "type N = Int[0, 5]; table T { balance: N; }
        transaction t(after: T, other: T)() { set after.balance = after.balance; }",
    )
    .unwrap();
}

#[test]
fn ensured_scalar_transition_keeps_structural_lowering_and_reification() {
    let source = "type N = Int[0, 5]; table T { n: N;
        transition increase(q: N) {
            require room: row.n + q <= 5;
            ensure changed: after.row.n == row.n + q;
            set n = row.n + q;
        }
    }";
    let program = crate::parser::parse(source).unwrap();
    let generated = crate::codegen::generate(&program).unwrap();
    crate::lowering_validation::validate(&program, &generated).unwrap();
    let certified = crate::scalar_certificate::attach_source(&generated, source);
    crate::scalar_certificate::reify(&program, source, &certified).unwrap();
}

#[test]
fn ensured_output_has_typed_goals_under_the_guard_domain() {
    let source = include_str!("../../examples/ensured-transfer.ral");
    let program = crate::parser::parse(source).unwrap();
    let dir = std::env::temp_dir().join(format!(
        "ral-ensured-typed-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    check(&program, &dir, Some(source)).unwrap();
    let doc: serde_json::Value = serde_json::from_slice(&fs::read(dir.join("typed-vc.json")).unwrap()).unwrap();
    let rows = doc["queries"].as_array().unwrap();
    let goal = |label: &str| {
        rows.iter()
            .find(|row| row["label"].as_str().unwrap().contains(label))
            .unwrap()
    };
    let single_domain = goal("transition Account.credit guard domain");
    let multi_domain = goal("transaction transfer guard domain");
    for (label, domain, binders) in [
        (
            "Account.credit postcondition credited",
            single_domain,
            vec!["amount", "row.balance", "row.active"],
        ),
        (
            "transaction transfer postcondition conserved",
            multi_domain,
            vec![
                "amount",
                "source.balance",
                "source.active",
                "destination.balance",
                "destination.active",
            ],
        ),
        (
            "transaction transfer postcondition unchanged",
            multi_domain,
            vec![
                "amount",
                "source.balance",
                "source.active",
                "destination.balance",
                "destination.active",
            ],
        ),
    ] {
        let post = goal(label);
        assert_eq!(domain["kind"], "exists");
        assert_eq!(post["kind"], "forall");
        assert_eq!(
            post["premises"], domain["premises"],
            "{label} must use exactly the guard domain"
        );
        assert!(post["goal"].as_u64().is_some(), "{label} has no positive goal");
        assert_eq!(
            post["binders"]
                .as_array()
                .unwrap()
                .iter()
                .map(|binder| binder["source"].as_str().unwrap())
                .collect::<Vec<_>>(),
            binders
        );
    }
    fs::remove_dir_all(&dir).unwrap();

    let bad = source.replace("set balance = row.balance + amount;", "set balance = row.balance;");
    let dir = std::env::temp_dir().join(format!(
        "ral-ensured-failed-typed-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    let error = check(&crate::parser::parse(&bad).unwrap(), &dir, Some(&bad)).unwrap_err();
    assert!(error.contains("postcondition credited"), "{error}");
    assert!(!dir.join("typed-vc.json").exists());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn typed_evidence_keeps_domain_polarity_and_nominal_bounds() {
    let source = "type Score = Int[-2, 4]; fn identity(score: Score) -> Score { score }";
    let program = crate::parser::parse(source).unwrap();
    let dir = std::env::temp_dir().join(format!(
        "ral-typed-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    check(&program, &dir, Some(source)).unwrap();
    let doc: serde_json::Value = serde_json::from_slice(&fs::read(dir.join("typed-vc.json")).unwrap()).unwrap();
    let rows = doc["queries"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0]["kind"], "exists");
    assert!(rows[0]["goal"].is_null());
    let witness = rows[0]["witness"][0].as_i64().unwrap();
    assert!((-2..=4).contains(&witness));
    assert_eq!(rows[1]["kind"], "forall");
    assert_eq!(rows[1]["binders"][0]["source"], "score");
    assert_eq!(rows[1]["binders"][0]["type"], 0);
    assert_eq!(doc["types"][0]["shape"]["range"], serde_json::json!([-2, 4]));
    assert_eq!(rows[1]["goal"], rows[0]["premises"][0]);
    let goal = rows[1]["goal"].as_u64().unwrap() as usize;
    assert_eq!(doc["nodes"][goal][1], "and");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn typed_evidence_scopes_bool_and_integer_branches() {
    let source = "type N = Int[0, 3];
        fn by_flag(x: Bool) -> N { if x == true { 1 } else { 1 + 1 } }
        fn by_count(x: N) -> N { if x == 1 { 2 } else { x } }";
    let program = crate::parser::parse(source).unwrap();
    let dir = std::env::temp_dir().join(format!(
        "ral-typed-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    check(&program, &dir, Some(source)).unwrap();
    let doc: serde_json::Value = serde_json::from_slice(&fs::read(dir.join("typed-vc.json")).unwrap()).unwrap();
    let rows = doc["queries"].as_array().unwrap();
    let domains: Vec<_> = rows.iter().filter(|q| q["kind"] == "exists").collect();
    assert_eq!(domains[0]["binders"][0]["sort"], "Bool");
    assert!(domains[0]["binders"][0]["type"].is_null());
    assert!(domains[0]["witness"][0].is_boolean());
    assert_eq!(domains[1]["binders"][0]["sort"], "Int");
    assert!(domains[1]["witness"][0].is_i64());
    let nodes = doc["nodes"].as_array().unwrap();
    let node = |v: &serde_json::Value| &nodes[v.as_u64().unwrap() as usize];
    let branches: Vec<_> = nodes.iter().filter(|n| n[1] == "ite").collect();
    assert_eq!(node(&node(&branches[0][2])[2])[0], "Prop");
    assert_eq!(node(&node(&branches[1][2])[2])[0], "Int");
    assert_eq!(node(rows[1]["premises"].as_array().unwrap().last().unwrap())[1], "not");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn typed_evidence_rejects_unsupported_and_failed_queries_without_publication() {
    for (source, error) in [
        (
            "type N = Int[0, 3]; fn wrong(x: N) -> N { x + 1 }",
            "unproved obligation",
        ),
        (
            "type N = Int[0, 3]; type M = Option[N]; fn identity(x: M) -> M { x }",
            "unsupported typed VC type",
        ),
    ] {
        let dir = std::env::temp_dir().join(format!(
            "ral-typed-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        let program = crate::parser::parse(source).unwrap();
        let message = check(&program, &dir, Some(source)).unwrap_err();
        assert!(message.contains(error), "{message}");
        assert!(!dir.join("typed-vc.json").exists());
        fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn solver_retains_inputs_outputs_and_counterexample_model() {
    let source = "type N = Int[0, 10]; fn wrong(x: N) -> N { x + 1 }";
    let program = crate::parser::parse(source).unwrap();
    let directory = std::env::temp_dir().join(format!(
        "ral-proof-receipt-{}-{}",
        std::process::id(),
        SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()
    ));
    let result = check(&program, &directory, None);
    export_case(source, &result);
    result.expect_err("overflowing result was admitted");
    // Directory order differs between file systems, so look at every retained run
    // and every model instead of the first entry read_dir returns.
    let mut runs: Vec<_> = fs::read_dir(&directory).unwrap().map(|e| e.unwrap().path()).collect();
    runs.sort();
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    for run in &runs {
        let mut entries: Vec<_> = fs::read_dir(run).unwrap().map(|e| e.unwrap().path()).collect();
        entries.sort();
        files.extend(entries);
    }
    let name = |p: &std::path::PathBuf| p.file_name().unwrap().to_string_lossy().into_owned();
    assert!(files.iter().any(|p| name(p).ends_with(".smt2")));
    assert!(files.iter().any(|p| name(p).ends_with(".stderr")));
    let models: Vec<_> = files.iter().filter(|p| name(p).ends_with("-model.stdout")).collect();
    assert!(!models.is_empty(), "solver counterexample model was not retained");
    let witnesses: Vec<i64> = models
        .iter()
        .filter_map(|path| {
            let model = fs::read_to_string(path).unwrap();
            let tokens: Vec<_> = model
                .split(|ch: char| ch.is_whitespace() || ch == '(' || ch == ')')
                .filter(|part| !part.is_empty())
                .map(str::to_owned)
                .collect();
            let parameter = tokens.iter().position(|part| part == "param_0")?;
            assert_eq!(tokens[parameter + 1], "Int");
            tokens[parameter + 2].parse().ok()
        })
        .collect();
    assert!(!witnesses.is_empty(), "model has no input parameter witness");
    assert!(
        witnesses
            .iter()
            .any(|witness| (0..=10).contains(witness) && witness + 1 > 10),
        "retained model does not witness the rejected postcondition: {witnesses:?}"
    );
}

#[test]
fn fenced_transitions_require_declared_coordinator_and_authenticated_owner() {
    let source = format!(
        "coordinator InventoryLeader {{ permit role 0; }}\n{}",
        OWNED_RESERVE
            .replace("owned by owner_id;", "owned by owner_id; tenant by owner_id;")
            .replace(
                "keyed transition reserve",
                "fenced InventoryLeader keyed transition reserve"
            )
    );
    verify(&source).unwrap();
    rejects(&source.replace("coordinator InventoryLeader { permit role 0; }", ""));
    rejects(&source.replace("owned by owner_id;", ""));
    rejects(&source.replace("tenant by owner_id;", ""));
    rejects(&source.replace("permit role 0;", ""));
    rejects(&source.replace("permit role 0;", "permit role 0; permit role 0;"));
    rejects(&source.replace(
        "coordinator InventoryLeader { permit role 0; }",
        "coordinator InventoryLeader { permit role 0; } coordinator InventoryLeader { permit role 0; }",
    ));
    rejects(
        &source
            .replace(
                "coordinator InventoryLeader { permit role 0; }",
                "coordinator InventoryLeader { permit role 0; } coordinator InventoryLeader2 { permit role 0; }",
            )
            .replace("fenced InventoryLeader keyed", "fenced InventoryLeader3 keyed"),
    );
    rejects(&source.replace(
        "  fenced InventoryLeader keyed transition reserve",
        "  transition ordinary() { set stock = 0; }\n  fenced InventoryLeader keyed transition reserve",
    ));
}

#[test]
fn migration_contract_requires_complete_explicit_checked_mappings() {
    let source = include_str!("../../examples/evolution.ral");
    verify(source).unwrap();
    rejects(&source.replace("map expires_at from expires_absolute;", ""));
    rejects(&source.replace(
        "convert status from status { Active => Active, Archived => Archived };",
        "map status from status;",
    ));
    rejects(&source.replace(
        "convert status from status { Active => Active, Archived => Archived };",
        "convert status from status { Archived => Archived };",
    ));
    rejects(&source.replace("map owner_id from owner_id;", "map owner_id from units;"));
    rejects(&source.replace(
        "    status: LegacyStatus;\n    owned by owner_id;",
        "    status: LegacyStatus;",
    ));
    rejects(&source.replace(
        "retention Records { expires expires_at; hold legal_hold; }",
        "retention Records { expires units; hold status; }",
    ));
}

#[test]
fn durable_effects_reuse_nominal_transition_checks() {
    let source = r#"
        type Units = Int[0, 20];
        type Other = Int[0, 20];
        table Orders {
            stock: Units;
            transition reserve(q: Units) {
                require enough: row.stock >= q;
                set stock = row.stock - q;
            }
        }
        queue Incoming {
            message: Units; version 1; attempts 3; effect Orders.reserve;
        }
        job Fulfillment {
            checkpoint: Units; attempts 3; effect Orders.reserve;
        }
    "#;
    verify(source).unwrap();
    rejects(&source.replace("message: Units", "message: Other"));
    rejects(&source.replace("checkpoint: Units", "checkpoint: Other"));
    rejects(&source.replace("version 1", "version 0"));
    rejects(&source.replace("attempts 3", "attempts 0"));
    rejects(&source.replace("effect Orders.reserve", "effect Orders.missing"));
    rejects(&source.replace("transition reserve", "keyed transition reserve"));
    rejects(&source.replace("effect Orders.reserve", "effect Wrong.reserve"));
}

#[test]
fn periodic_job_cannot_confuse_one_shot_compensation_with_global_rollback() {
    let source = r#"
        type Units = Int[0, 10];
        table Orders {
            amount: Units;
            transition advance(q: Units) { require bounded: row.amount >= q; set amount = row.amount - q; }
        }
        job Recurring {
            checkpoint: Units; attempts 2; period_ms 10;
            effect Orders.advance; compensate Orders.advance;
        }
    "#;
    rejects(source);
    rejects(&source.replace("period_ms 10", "period_ms 0"));
}

const TRANSFER: &str = include_str!("../../examples/transfer.ral");

#[test]
fn multirow_transfer_proves_conservation_and_current_attempt_guards() {
    verify(TRANSFER).unwrap();
    rejects(&TRANSFER.replace("set to.balance = to.balance + amount;", "set to.balance = to.balance;"));
    rejects(&TRANSFER.replace("require funds: from.balance >= amount;", ""));
    rejects(&TRANSFER.replace("require space: to.balance + amount <= 1000000;", ""));
    rejects(&TRANSFER.replace(
        "require space: to.balance + amount <= 1000000;",
        "require space: to.balance + amount <= 1000000; require lie: to.balance > 1000000;",
    ));
}

#[test]
fn multirow_rejects_immutable_owner_and_bad_participant_types() {
    let owned = TRANSFER.replace("balance: Money;", "balance: Money; owner: Money; owned by owner;");
    rejects(&owned.replace(
        "set to.balance = to.balance + amount;",
        "set to.balance = to.balance + amount; set to.owner = amount;",
    ));
    rejects(&TRANSFER.replace("to: Account", "to: Missing"));
    rejects(&TRANSFER.replace("to: Account", "from: Account"));
}

#[test]
fn retryable_multirow_body_cannot_call_network_or_dynamic_io() {
    rejects(&TRANSFER.replace(
        "set to.balance = to.balance + amount;",
        "set to.balance = post_http(amount);",
    ));
}

#[test]
fn cross_table_reservation_conserves_sum_and_rejects_split_effect() {
    let source = include_str!("../../examples/reservation-atomic.ral");
    verify(source).unwrap();
    rejects(&source.replace(
        "set reservation.held = reservation.held + units;",
        "set reservation.held = reservation.held;",
    ));
}

#[test]
fn relational_keys_and_schema_versions_are_checked_before_sql_generation() {
    let declarations = "type Product = Int[0,100]; type Other = Int[0,100]; table Parent { version 2; code: Product; unique (code); } ";
    verify(
        &(declarations.to_owned()
            + "table Child { version 2; parent: Product; foreign (parent) references Parent (code); }"),
    )
    .unwrap();
    rejects(
        &(declarations.to_owned()
            + "table Child { version 3; parent: Product; foreign (parent) references Parent (code); }"),
    );
    rejects(
        &(declarations.to_owned()
            + "table Child { version 2; parent: Other; foreign (parent) references Parent (code); }"),
    );
    rejects(
        &(declarations.to_owned()
            + "table Child { version 2; parent: Product; foreign (parent) references Parent (id, code); }"),
    );
    rejects("type N = Int[0,100]; table P { n: N; } table C { n: N; foreign (n) references P (n); }");
    rejects("type N = Int[0,100]; table P { n: N; unique (missing); }");
    rejects("type N = Int[0,100]; table P { n: N; unique (n,n); }");
    verify("type N = Int[0,100]; table P { a: N; b: N; unique (a,b); } table C { x: N; y: N; foreign (x,y) references P (a,b); }").unwrap();
}

#[test]
fn versioned_routes_bind_only_checked_scalar_operations() {
    let source = r#"
type Units = Int[0, 10];
table T {
    stock: Units;
    keyed transition move(q: Units) {
        require enough: row.stock >= q;
        set stock = row.stock - q;
    }
}
route move_v1 {
    method: POST; table: T; transition: move; version: 1; format: json;
    query q: Units;
}
"#;
    verify(source).unwrap();
    verify("type route = Int[0,1]; table T { route: route; }").unwrap();
    rejects(&source.replace("query q: Units;", "query other: Units;"));
    rejects(&source.replace("query q: Units;", "query q: Bool;"));
    rejects(&source.replace("version: 1;", "version: 0;"));
    rejects(&source.replace("format: json;", "format: yaml;"));
    rejects(&source.replace("method: POST;", "method: GET;"));
    rejects(&source.replace("query q: Units;", "query q: Units; header q: Units;"));
    rejects(&source.replace("query q: Units;", "stream;"));
    rejects(&source.replace("format: json;", "format: json; body_limit: 65537;"));
}

#[test]
fn named_records_and_general_variants_preserve_nominal_fields_and_exhaustiveness() {
    verify(include_str!("../../examples/typed-command.ral")).unwrap();
    rejects(
        r#"
        type OrderId = Int[1, 10]; type Dollars = Int[0, 10];
        record Command { id: OrderId; amount: Dollars; }
        fn wrong(id: OrderId, amount: Dollars) -> Command {
            Command { id: amount, amount: id }
        }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10]; variant Decision { Accepted(N), Rejected }
        fn wrong(value: Decision) -> N {
            match value { Decision.Accepted(x) => x }
        }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10]; record Pair { first: N; second: N; }
        fn wrong(x: N) -> Pair { Pair { first: x, first: x } }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10]; variant Decision { Accepted(N), Rejected }
        fn wrong(x: N) -> Decision { Decision.Accepted(x + 1) }
    "#,
    );
}

#[test]
fn function_preconditions_are_nonvacuous_checked_at_call_and_results_are_proven() {
    verify(
        r#"
        type N = Int[0, 10]; type Small = Int[0, 5];
        fn reduce(x: N) -> Small {
            require small: x <= 5;
            ensure equals_argument: convert[N](result) == x;
            narrow[Small](x)
        }
        fn caller(x: N) -> Small {
            if x <= 5 { reduce(x) } else { reduce(0) }
        }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type N = Int[0, 10];
        fn impossible(x: N) -> N { require invalid: x < 0; x }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10];
        fn positive(x: N) -> N { require positive: x > 0; x }
        fn caller(x: N) -> N { positive(x) }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10];
        fn broken(x: N) -> N { ensure false_claim: result < x; x }
    "#,
    );
}

#[test]
fn conversions_are_explicit_and_narrowing_needs_an_evaluated_proof() {
    verify(
        r#"
        type Wide = Int[0, 10]; type Small = Int[0, 5];
        fn widen(x: Small) -> Wide { convert[Wide](x) }
        fn clamp(x: Wide) -> Small { if x <= 5 { narrow[Small](x) } else { 5 } }
    "#,
    )
    .unwrap();
    rejects("type A = Int[0, 10]; type B = Int[0, 5]; fn bad(x: A) -> B { convert[B](x) }");
    rejects("type A = Int[0, 10]; type B = Int[0, 5]; fn bad(x: A) -> B { narrow[B](x) }");
    rejects("type A = Int[0, 10]; enum E { One } fn bad(x: A) -> E { narrow[E](x) }");
}

#[test]
fn mandatory_results_cannot_be_silently_discarded() {
    rejects(
        r#"
        type N = Int[0, 10]; type R = Result[N, Bool];
        fn erase(outcome: R) -> N { 0 }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10]; type R = Result[N, Bool];
        fn partial(outcome: R, choose: Bool) -> N {
            if choose { match outcome { R.Ok(value) => value, R.Err(error) => 0 } } else { 0 }
        }
    "#,
    );
    verify(
        r#"
        type N = Int[0, 10]; type R = Result[N, Bool];
        fn forward(outcome: R) -> R { outcome }
        fn handle(outcome: R) -> N {
            match forward(outcome) { R.Ok(value) => value, R.Err(error) => 0 }
        }
    "#,
    )
    .unwrap();
}

#[test]
fn fixed_decimal_loses_no_precision_and_rescale_is_exact_or_rejected() {
    verify(
        r#"
        type Dollars = Decimal[2, -10000, 10000];
        type Mills = Decimal[3, -100000, 100000];
        fn sum(x: Dollars) -> Dollars { if x < decimal[Dollars](100.00) { x + decimal[Dollars](0.01) } else { x } }
        fn widen(x: Dollars) -> Mills { rescale[Mills](x) }
        fn exact(x: Mills) -> Dollars {
            if x == decimal[Mills](1.230) { rescale[Dollars](x) } else { decimal[Dollars](0.00) }
        }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type Dollars = Decimal[2, 0, 10000];
        fn fractional() -> Dollars { decimal[Dollars](1.234) }
    "#,
    );
    rejects(
        r#"
        type Dollars = Decimal[2, 0, 10000]; type Mills = Decimal[3, 0, 100000];
        fn lossy(x: Mills) -> Dollars { rescale[Dollars](x) }
    "#,
    );
    rejects(
        r#"
        type Dollars = Decimal[2, 0, 10000]; type Euros = Decimal[2, 0, 10000];
        fn mixed(x: Dollars, y: Euros) -> Dollars { x + y }
    "#,
    );
    rejects("type Dollars = Decimal[2, 0, 10000]; fn wrong(x: Dollars) -> Dollars { x + 1 }");
}

#[test]
fn explicit_decimal_rounding_is_half_away_from_zero_and_range_checked() {
    verify(include_str!("../../examples/wide-integer.ral")).unwrap();
    verify(
        r#"
        type Mills = Decimal[3, -100000, 100000];
        type Dollars = Decimal[2, -10000, 10000];
        fn settle(x: Mills) -> Dollars { round[Dollars](x) }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type Mills = Decimal[3, -100000, 100000];
        type Dollars = Decimal[2, -999, 999];
        fn unsafe_round(x: Mills) -> Dollars { round[Dollars](x) }
    "#,
    );
    rejects(
        r#"
        type Mills = Decimal[3, -100000, 100000];
        type Dollars = Decimal[2, -10000, 10000];
        fn cannot_round_up(x: Dollars) -> Mills { round[Mills](x) }
    "#,
    );
}

#[test]
fn fixed_decimal_multiply_and_divide_prove_exact_scale_and_nonzero_divisor() {
    verify(include_str!("../../examples/wide-integer.ral")).unwrap();
    verify(
        r#"
        type Money = Decimal[2, -10000, 10000];
        fn times_unit(x: Money) -> Money {
            multiply[Money](x, decimal[Money](1.00))
        }
        fn divided_on_narrow_path(x: Money) -> Money {
            if x == decimal[Money](4.00) { divide[Money](x, decimal[Money](2.00)) }
            else { decimal[Money](0.00) }
        }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type Money = Decimal[2, -10000, 10000];
        fn unsafe_quotient() -> Money {
            divide[Money](decimal[Money](1.00), decimal[Money](0.00))
        }
    "#,
    );
    rejects(
        r#"
        type Money = Decimal[2, -10000, 10000];
        fn lossy_product() -> Money {
            multiply[Money](decimal[Money](0.01), decimal[Money](0.01))
        }
    "#,
    );
    rejects(
        r#"
        type Huge = Decimal[0, 0, 9223372036854775807];
        type Micro = Decimal[18, 0, 9223372036854775807];
        fn overflow() -> Micro {
            multiply[Micro](decimal[Huge](9223372036854775807), decimal[Huge](9223372036854775807))
        }
    "#,
    );
}

#[test]
fn wide_nominal_integer_arithmetic_has_checked_native_capacity() {
    verify(include_str!("../../examples/wide-integer.ral")).unwrap();
    verify(
        r#"
        type Wide = BigInt[130];
        fn negate(x: Wide) -> Wide { -x }
        fn double(x: Wide) -> Wide {
            if x <= big[Wide]("680564733841876926926749214863536422911") &&
                x >= big[Wide]("-680564733841876926926749214863536422911") {
                x * 2
            } else { big[Wide]("0") }
        }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type Wide = BigInt[65];
        fn overflow() -> Wide { big[Wide]("36893488147419103231") + big[Wide]("1") }
    "#,
    );
    rejects(
        r#"
        type Wide = BigInt[65];
        fn overflow() -> Wide { big[Wide]("36893488147419103232") }
    "#,
    );
    rejects(
        r#"
        type Dollars = BigInt[128]; type Euros = BigInt[128];
        fn mixed(x: Dollars, y: Euros) -> Dollars { x + y }
    "#,
    );
    rejects("type Wide = BigInt[524289]; fn wrong() -> Wide { big[Wide](\"1\") }");
}

#[test]
fn record_invariants_reject_unreachable_field_combinations_and_unsafe_construction() {
    verify(
        r#"
        type N = Int[0, 10];
        record Balanced {
            left: N;
            right: N;
            invariant conserved: value.left + value.right == 10;
        }
        fn reverse(pair: Balanced) -> Balanced {
            Balanced { left: pair.right, right: pair.left }
        }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type N = Int[0, 10];
        record Balanced {
            left: N; right: N;
            invariant conserved: value.left + value.right == 10;
        }
        fn broken(x: N) -> Balanced { Balanced { left: x, right: x } }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10];
        record Impossible {
            left: N; right: N;
            invariant forbidden: value.left > 10;
        }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10];
        record Balanced {
            left: N; right: N;
            invariant conserved: value.left + value.right == 10;
        }
        fn projected(x: N) -> N { Balanced { left: x, right: x }.left }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 10];
        record Balanced {
            left: N; right: N;
            invariant conserved: value.left + value.right == 10;
        }
        type Maybe = Option[Balanced];
        fn wrapped(x: N) -> Maybe { Maybe.Some(Balanced { left: x, right: x }) }
    "#,
    );
    rejects(
        r#"
        type N = Int[0, 9223372036854775807];
        record Unsafe {
            n: N;
            invariant zero: value.n == 0;
            invariant increments: value.n + 1 > 0;
        }
    "#,
    );
    verify(
        r#"
        type N = Int[0, 10];
        record Balanced {
            left: N; right: N;
            invariant conserved: value.left + value.right == 10;
        }
        fn safe() -> Balanced {
            if false { Balanced { left: 0, right: 0 } }
            else { Balanced { left: 0, right: 10 } }
        }
    "#,
    )
    .unwrap();
}

#[test]
fn utf8_text_and_opaque_bytes_have_distinct_nominal_byte_lengths() {
    verify(include_str!("../../examples/unicode-bytes.ral")).unwrap();
    verify(
        r#"
        type Word = Text[4]; type Blob = Bytes[4];
        fn same(x: Word, y: Word) -> Bool { x == y }
        fn binary(x: Blob, y: Blob) -> Bool { x == y }
    "#,
    )
    .unwrap();
    rejects(
        r#"
        type Word = Text[3]; fn too_long() -> Word { text[Word]("🙂") }
    "#,
    );
    rejects(
        r#"
        type Blob = Bytes[1]; fn too_long() -> Blob { bytes[Blob]("00FF") }
    "#,
    );
    rejects(
        r#"
        type Word = Text[4]; type Blob = Bytes[4];
        fn mismatched(x: Word, y: Blob) -> Bool { x == y }
    "#,
    );
    rejects(
        r#"
        type Word = Text[4]; type Short = Int[0, 1];
        fn length_overflow(x: Word) -> Short { length[Short](x) }
    "#,
    );
}

#[test]
fn independent_validation_flags_are_all_constructed_and_counted() {
    verify(include_str!("../../examples/validation.ral")).unwrap();
    rejects(
        r#"
        type N = Int[0, 2];
        record Validation { first: Bool; second: Bool; }
        fn broken(x: N) -> Validation { Validation { first: x == 0 } }
    "#,
    );
}

#[test]
fn fenced_table_cannot_be_written_without_a_coordinator_lease() {
    let base = r#"
        type N = Int[0, 10];
        coordinator Leader { permit role 0; }
        table Secure {
            version 1; owned by owner_id; tenant by owner_id; audit; observe;
            owner_id: N; amount: N; expiry: N; held: Bool;
            fenced Leader transition assign(value: N) { set amount = value; }
        }
    "#;
    verify(base).unwrap();
    rejects(&format!(
        "{base}transaction bypass(a: Secure, b: Secure)(value: N) {{
        set a.amount = value; set b.amount = value;
    }}"
    ));
    rejects(&format!(
        "{base}queue Mail {{ message: N; version 1; attempts 2; effect Secure.assign; }}"
    ));
    rejects(&format!(
        "{base}job Timer {{ checkpoint: N; attempts 2; effect Secure.assign; }}"
    ));
    rejects(&format!("{base}retention Secure {{ expires expiry; hold held; }}"));
}

#[test]
fn migrations_require_complete_fields_and_accept_declared_policy_changes() {
    let base = r#"
        type N = Int[0, 10];
        table Account {
            version 1; owned by owner_id; owner_id: N; balance: N;
        }
        evolve Account {
            previous { owned by owner_id; owner_id: N; balance: N; }
            map owner_id from owner_id; map balance from balance;
        }
    "#;
    verify(base).unwrap();
    rejects(&base.replacen(
        "owned by owner_id; owner_id: N; balance: N;",
        "owned by owner_id; tenant by tenant_id; owner_id: N; tenant_id: N; balance: N;",
        1,
    ));
    verify(&base.replacen(
        "owned by owner_id; owner_id: N; balance: N;",
        "owned by owner_id; permit read role 2; owner_id: N; balance: N;",
        1,
    ))
    .unwrap();
}

#[test]
fn typed_transitions_prove_nested_record_preservation_and_lower_natively() {
    let good = r#"
        type N = Int[0, 10];
        record Pair {
            low: N;
            high: N;
            invariant ordered: value.low <= value.high;
        }
        type Maybe = Option[Pair];
        table T {
            value: Pair;
            optional: Maybe;
            invariant always_ordered: row.value.low <= row.value.high;
            keyed transition replace(candidate: Pair, next: Maybe) {
                set value = candidate;
                set optional = next;
            }
        }
        route create_v1 { method: POST; table: T; version: 1; format: json; body_limit: 1024; }
        route replace_v1 { method: POST; table: T; transition: replace; version: 1; format: json; body_limit: 1024; }
    "#;
    verify(good).unwrap();
    crate::codegen::generate(&crate::parser::parse(good).unwrap()).unwrap();
    let bad = good.replace(
        "set value = candidate;",
        "set value = Pair { low: row.value.high, high: row.value.low };",
    );
    rejects(&bad);
}

#[test]
fn secret_flows_are_closed_to_crypto_and_certificate_profiles() {
    let good = r#"
        type Key = Secret[32];
        type Message = Bytes[128];
        type Digest = Bytes[32];
        crypto Hash(input: Message) -> Digest {
            permit write role 3;
            sha256(input)
        }
    "#;
    verify(good).unwrap();
    crate::codegen::generate(&crate::parser::parse(good).unwrap()).unwrap();
    rejects(&good.replace("type Digest = Bytes[32];", "type Digest = Secret[32];"));
    rejects("type Key = Secret[32]; record Leaked { content: Key; }");
    let program = crate::parser::parse(good).unwrap();
    let emitted = crate::codegen::generate(&program).unwrap();
    assert!(crate::lowering_validation::validate(&program, &emitted).is_err());
}

#[test]
fn pure_collection_find_lowers_as_nominal_option_without_dropping_collection_outputs() {
    let source = include_str!("../../examples/typed-collections.ral");
    verify(source).unwrap();
    crate::codegen::generate(&crate::parser::parse(source).unwrap()).unwrap();
}

#[test]
fn intrinsic_names_preserve_fields_variables_and_forward_function_calls() {
    let source = r#"
        type N = Int[0, 10];
        record Item { bytes: N; }
        fn forward(bytes: N) -> N { add(bytes) }
        fn add(x: N) -> N { x }
        fn bytes(x: N) -> N { x }
        fn call() -> N { bytes(3) }
        fn field(item: Item) -> N { item.bytes }
    "#;
    verify(source).unwrap();
    rejects(&source.replace("fn add(x: N) -> N { x }", "fn add(x: N) -> N { x + 1 }"));
}
