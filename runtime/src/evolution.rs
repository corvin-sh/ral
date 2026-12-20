//! Explicit operator migration, retention, and history metadata. No application SQL is exposed.
use super::*;

pub const MIGRATIONS_TABLE: &str = "ral_internal_migrations";
pub const MIGRATIONS_SQL: &str = "CREATE TABLE \"ral_internal_migrations\" (\"table_name\" TEXT PRIMARY KEY, \"signature\" TEXT NOT NULL, \"phase\" INTEGER NOT NULL CHECK (\"phase\" IN (0, 1)), \"cursor\" INTEGER NOT NULL) WITHOUT ROWID";
pub const BACKFILL_TABLE: &str = "ral_internal_backfill";
pub const BACKFILL_SQL: &str = "CREATE TABLE \"ral_internal_backfill\" (\"table_name\" TEXT NOT NULL, \"id\" INTEGER NOT NULL, \"old\" BLOB NOT NULL, \"new\" BLOB NOT NULL, PRIMARY KEY (\"table_name\", \"id\")) WITHOUT ROWID";
pub const TOMBSTONES_TABLE: &str = "ral_internal_retained_ids";
pub const TOMBSTONES_SQL: &str = "CREATE TABLE \"ral_internal_retained_ids\" (\"table_name\" TEXT NOT NULL, \"id\" INTEGER NOT NULL, PRIMARY KEY (\"table_name\", \"id\")) WITHOUT ROWID";
pub const HISTORY_TABLE: &str = "ral_internal_history";
pub const HISTORY_SQL: &str = "CREATE TABLE \"ral_internal_history\" (\"slot\" INTEGER PRIMARY KEY CHECK (\"slot\" = 1), \"generation\" TEXT NOT NULL CHECK (length(\"generation\") BETWEEN 16 AND 128))";
// A legacy event has no reconstructible producer or source authority.
const LEGACY_OUTBOX_SQL: &str = "CREATE TABLE \"ral_internal_outbox\" (\"event_id\" TEXT PRIMARY KEY CHECK (typeof(\"event_id\") = 'text' AND length(CAST(\"event_id\" AS BLOB)) BETWEEN 1 AND 128), \"payload\" TEXT NOT NULL CHECK (typeof(\"payload\") = 'text'), \"delivered\" INTEGER NOT NULL CHECK (\"delivered\" IN (0, 1))) WITHOUT ROWID";

pub struct Mapping {
    pub source: usize,
    pub target: usize,
    /// Old enum ordinal -> new enum ordinal. Empty for a direct scalar copy.
    pub enum_cases: &'static [i64],
}
pub struct Evolution {
    pub table: &'static str,
    pub previous: &'static [Field],
    pub previous_owner: Option<usize>,
    pub previous_tenant: Option<usize>,
    pub previous_policies: &'static [Policy],
    pub previous_uniques: &'static [relational::Key],
    pub previous_indexes: &'static [relational::Key],
    pub previous_foreign_keys: &'static [relational::ForeignKey],
    pub previous_version: Option<i64>,
    pub mappings: &'static [Mapping],
}
pub struct Retention {
    pub table: &'static str,
    pub expires: usize,
    pub hold: usize,
}

fn old_table(table: &Table, evolution: &Evolution) -> String {
    let old = Table {
        name: table.name,
        fields: evolution.previous,
        owner: evolution.previous_owner,
        tenant: evolution.previous_tenant,
        policies: evolution.previous_policies,
        invariants: &[],
        transitions: &[],
    };
    let spec = relational::TableSchema {
        name: table.name,
        version: evolution.previous_version.unwrap_or(0),
        uniques: evolution.previous_uniques,
        indexes: evolution.previous_indexes,
        foreign_keys: evolution.previous_foreign_keys,
    };
    relational::table_sql(&old, &spec)
}

fn signature(schema: &Schema, table: &Table, evolution: &Evolution) -> String {
    let target = schema.catalog.tables.iter().find(|spec| spec.name == table.name);
    let target_sql = target
        .map(|spec| relational::table_sql(table, spec))
        .unwrap_or_else(|| canonical_schema(table));
    let mut text = format!("{}\n{}\nprevious_owner={:?}\nprevious_tenant={:?}\nprevious_version={:?}\nowner={:?}\ntenant={:?}\ntarget_version={:?}",
        old_table(table, evolution), target_sql, evolution.previous_owner,
        evolution.previous_tenant, evolution.previous_version, table.owner, table.tenant,
        target.map(|spec| spec.version));
    for policy in table.policies {
        text.push_str(&format!(
            "\ntarget_policy:{}:{}:{:?}",
            policy.action, policy.role, policy.attribute
        ));
    }
    if let Some(spec) = target {
        for key in spec.uniques {
            text.push_str(&format!("\ntarget_unique:{:?}", key.fields));
        }
        for key in spec.indexes {
            text.push_str(&format!("\ntarget_index:{:?}", key.fields));
        }
        for fk in spec.foreign_keys {
            text.push_str(&format!(
                "\ntarget_fk:{:?}:{}:{:?}",
                fk.fields, fk.target, fk.target_fields
            ));
        }
    }
    for policy in evolution.previous_policies {
        text.push_str(&format!(
            "\npolicy:{}:{}:{:?}",
            policy.action, policy.role, policy.attribute
        ));
    }
    for key in evolution.previous_uniques {
        text.push_str(&format!("\nunique:{:?}", key.fields));
    }
    for key in evolution.previous_indexes {
        text.push_str(&format!("\nindex:{:?}", key.fields));
    }
    for fk in evolution.previous_foreign_keys {
        text.push_str(&format!("\nfk:{:?}:{}:{:?}", fk.fields, fk.target, fk.target_fields));
    }
    for map in evolution.mappings {
        text.push_str(&format!("\n{}:{}:{:?}", map.source, map.target, map.enum_cases));
    }
    text
}

fn blob(values: &[i64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(values.len() * 8);
    for value in values {
        out.extend_from_slice(&value.to_be_bytes());
    }
    out
}
fn unpack(bytes: &[u8], count: usize) -> Result<Vec<i64>, Failure> {
    if bytes.len() != count * 8 {
        return Err(Failure::internal("corrupt migration row length"));
    }
    Ok(bytes
        .chunks_exact(8)
        .map(|b| i64::from_be_bytes(b.try_into().expect("8 bytes")))
        .collect())
}
fn mapped_row(table: &Table, evolution: &Evolution, old_values: &[i64]) -> Result<Vec<i64>, Failure> {
    let mut output = vec![0; table.fields.len()];
    for map in evolution.mappings {
        let mut value = old_values[map.source];
        if !map.enum_cases.is_empty() {
            value = *map
                .enum_cases
                .get(usize::try_from(value).map_err(|_| Failure::internal("negative old enum ordinal"))?)
                .ok_or_else(|| Failure::internal("invalid old enum ordinal"))?;
        }
        output[map.target] = value;
    }
    validate_row(table, &output)?;
    Ok(output)
}

pub(super) fn validate(
    tables: &[Table],
    catalog: &relational::Catalog,
    evolutions: &[Evolution],
    retentions: &[Retention],
) -> Result<(), String> {
    let mut names = HashSet::new();
    for table in tables {
        if [MIGRATIONS_TABLE, BACKFILL_TABLE, TOMBSTONES_TABLE, HISTORY_TABLE]
            .iter()
            .any(|reserved| table.name.eq_ignore_ascii_case(reserved))
        {
            return Err(format!("reserved internal table name: {}", table.name));
        }
    }
    for evolution in evolutions {
        let table = tables
            .iter()
            .find(|table| table.name == evolution.table)
            .ok_or("unknown evolution table")?;
        if typed_table(table) {
            return Err(format!("migration requires scalar table ABI: {}", table.name));
        }
        if !names.insert(evolution.table)
            || evolution.previous.is_empty()
            || evolution.mappings.len() != table.fields.len()
        {
            return Err(format!("duplicate or incomplete migration for {}", evolution.table));
        }
        validate_fields(evolution.previous, true)?;
        for (label, before, after) in [
            ("owner", evolution.previous_owner, table.owner),
            ("tenant", evolution.previous_tenant, table.tenant),
        ] {
            match (before, after) {
                (None, None) => (),
                (Some(old), Some(new)) => {
                    let field = evolution
                        .previous
                        .get(old)
                        .ok_or("previous authority index out of range")?;
                    if !matches!(&field.kind, Kind::Int { min, .. } if *min >= 0)
                        || !evolution.mappings.iter().any(|m| {
                            m.source == old
                                && m.target == new
                                && m.enum_cases.is_empty()
                                && field.name == table.fields[new].name
                        })
                    {
                        return Err(format!("migration must preserve old authenticated {label}"));
                    }
                }
                _ => return Err(format!("previous and new {label} declarations differ")),
            }
        }
        for policy in evolution.previous_policies {
            if !matches!(policy.action, "read" | "write")
                || policy.role < 0
                || policy.attribute.is_some_and(|(slot, _)| {
                    !matches!(evolution.previous.get(slot).map(|f| &f.kind), Some(Kind::Int { .. }))
                })
            {
                return Err("invalid previous access policy".into());
            }
        }
        let previous = Table {
            name: table.name,
            fields: evolution.previous,
            owner: evolution.previous_owner,
            tenant: evolution.previous_tenant,
            policies: evolution.previous_policies,
            invariants: &[],
            transitions: &[],
        };
        let previous_catalog = relational::Catalog {
            tables: &[relational::TableSchema {
                name: table.name,
                version: evolution.previous_version.unwrap_or(0),
                uniques: evolution.previous_uniques,
                indexes: evolution.previous_indexes,
                foreign_keys: &[],
            }],
        };
        relational::definitions(&[previous], &previous_catalog)?;
        for fk in evolution.previous_foreign_keys {
            let target = tables
                .iter()
                .find(|candidate| candidate.name == fk.target)
                .ok_or("unknown previous foreign key target")?;
            let old_target = evolutions.iter().find(|candidate| candidate.table == target.name);
            let target_fields = old_target.map(|e| e.previous).unwrap_or(target.fields);
            let target_uniques = old_target.map(|e| e.previous_uniques).unwrap_or_else(|| {
                catalog
                    .tables
                    .iter()
                    .find(|spec| spec.name == target.name)
                    .map(|spec| spec.uniques)
                    .unwrap_or(&[])
            });
            if fk.fields.is_empty()
                || fk.fields.len() != fk.target_fields.len()
                || fk
                    .fields
                    .iter()
                    .any(|name| *name != "id" && !evolution.previous.iter().any(|f| f.name == *name))
                || fk
                    .target_fields
                    .iter()
                    .any(|name| *name != "id" && !target_fields.iter().any(|f| f.name == *name))
                || !(fk.target_fields == ["id"] || target_uniques.iter().any(|key| key.fields == fk.target_fields))
            {
                return Err("invalid previous foreign key or referenced unique key".into());
            }
        }
        let mut targets = HashSet::new();
        for map in evolution.mappings {
            let old = evolution
                .previous
                .get(map.source)
                .ok_or("migration source index out of range")?;
            let new = table
                .fields
                .get(map.target)
                .ok_or("migration target index out of range")?;
            if !targets.insert(map.target) {
                return Err("duplicate migration target".into());
            }
            match (&old.kind, &new.kind) {
                (Kind::Int { .. }, Kind::Int { .. }) | (Kind::Bool, Kind::Bool) if map.enum_cases.is_empty() => (),
                (Kind::Enum(before), Kind::Enum(after)) if map.enum_cases.is_empty() && before == after => (),
                (Kind::Enum(before), Kind::Enum(after))
                    if map.enum_cases.len() == before.len()
                        && map
                            .enum_cases
                            .iter()
                            .all(|&value| value >= 0 && (value as usize) < after.len()) =>
                {
                    ()
                }
                _ => return Err("invalid migration conversion".into()),
            }
            if table.owner == Some(map.target)
                && (old.name != new.name
                    || !map.enum_cases.is_empty()
                    || !matches!((&old.kind, &new.kind), (Kind::Int { .. }, Kind::Int { .. })))
            {
                return Err("migration changes authenticated owner identity".into());
            }
        }
    }
    names.clear();
    for retention in retentions {
        let table = tables
            .iter()
            .find(|table| table.name == retention.table)
            .ok_or("unknown retention table")?;
        if typed_table(table) {
            return Err(format!("retention requires scalar table ABI: {}", table.name));
        }
        if !names.insert(retention.table)
            || !matches!(table.fields.get(retention.expires).map(|f| &f.kind), Some(Kind::Int { min, .. }) if *min >= 0)
            || !matches!(table.fields.get(retention.hold).map(|f| &f.kind), Some(Kind::Bool))
            || retention.expires == retention.hold
        {
            return Err(format!("invalid retention declaration for {}", retention.table));
        }
        if table.transitions.iter().any(|action| action.fence.is_some()) {
            return Err(format!("retention cannot bypass fenced table {}", table.name));
        }
    }
    Ok(())
}

pub(super) fn install_completed(connection: &Connection, schema: &Schema, tables: &[Table]) -> Result<(), Failure> {
    for evolution in schema.evolutions {
        let table = tables
            .iter()
            .find(|table| table.name == evolution.table)
            .expect("validated evolution");
        connection
            .execute(
                "INSERT INTO ral_internal_migrations (table_name, signature, phase, cursor) VALUES (?1, ?2, 1, -1)",
                rusqlite::params![table.name, signature(schema, table, evolution)],
            )
            .map_err(database_error)?;
    }
    Ok(())
}

pub(super) fn check_completed(connection: &Connection, schema: &Schema, tables: &[Table]) -> Result<(), Failure> {
    if schema.evolutions.is_empty() {
        return Ok(());
    }
    let count: i64 = connection
        .query_row("SELECT count(*) FROM ral_internal_migrations", [], |r| r.get(0))
        .map_err(database_error)?;
    if count != schema.evolutions.len() as i64 {
        return Err(Failure::internal("migration metadata incomplete"));
    }
    for evolution in schema.evolutions {
        let table = tables
            .iter()
            .find(|table| table.name == evolution.table)
            .expect("validated evolution");
        let row = connection
            .query_row(
                "SELECT signature, phase FROM ral_internal_migrations WHERE table_name = ?1",
                [table.name],
                |row| Ok((row.get::<_, String>(0)?, row.get::<_, i64>(1)?)),
            )
            .optional()
            .map_err(database_error)?;
        if row != Some((signature(schema, table, evolution), 1)) {
            return Err(Failure::new(
                500,
                "schema_mismatch",
                "migration metadata not complete for compiled program",
            ));
        }
    }
    let staged: i64 = connection
        .query_row("SELECT count(*) FROM ral_internal_backfill", [], |r| r.get(0))
        .map_err(database_error)?;
    if staged != 0 {
        return Err(Failure::internal("migration staging remains after completion"));
    }
    Ok(())
}

fn expected_objects(schema: &Schema, tables: &[Table], evolutions: &[Evolution], old: bool) -> Vec<(String, String)> {
    let mut objects: Vec<_> = schema
        .definitions
        .iter()
        .filter(|(name, _)| {
            !old || !evolutions.iter().any(|e| {
                name.starts_with(&format!("ral_unique_{}_", e.table))
                    || name.starts_with(&format!("ral_index_{}_", e.table))
            })
        })
        .map(|(name, sql)| {
            let previous = if old {
                evolutions.iter().find(|e| e.table == name)
            } else {
                None
            };
            let actual = previous.and_then(|e| tables.iter().find(|t| t.name == e.table).map(|t| old_table(t, e)));
            (
                name.clone(),
                if old && name == OUTBOX_TABLE {
                    LEGACY_OUTBOX_SQL.into()
                } else {
                    actual.unwrap_or_else(|| sql.clone())
                },
            )
        })
        .collect();
    if old {
        for evolution in evolutions {
            for (prefix, keys) in [
                ("ral_unique", evolution.previous_uniques),
                ("ral_index", evolution.previous_indexes),
            ] {
                for (index, key) in keys.iter().enumerate() {
                    let name = format!("{prefix}_{}_{}", evolution.table, index);
                    let columns = key
                        .fields
                        .iter()
                        .map(|field| quoted(field))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let unique = if prefix == "ral_unique" { "UNIQUE " } else { "" };
                    objects.push((
                        name.clone(),
                        format!(
                            "CREATE {unique}INDEX {} ON {} ({columns})",
                            quoted(&name),
                            quoted(evolution.table)
                        ),
                    ));
                }
            }
        }
    }
    objects
}

fn check_objects(
    connection: &Connection,
    expected: &[(String, String)],
    allow_missing_metadata: bool,
) -> Result<(), Failure> {
    let mut query = connection
        .prepare("SELECT type, name, tbl_name, sql FROM sqlite_schema ORDER BY name")
        .map_err(database_error)?;
    let mut rows = query.query([]).map_err(database_error)?;
    let mut found = HashSet::new();
    while let Some(row) = rows.next().map_err(database_error)? {
        let (kind, name, owner, sql): (String, String, String, Option<String>) = (
            row.get(0).map_err(database_error)?,
            row.get(1).map_err(database_error)?,
            row.get(2).map_err(database_error)?,
            row.get(3).map_err(database_error)?,
        );
        if name == HISTORY_TABLE {
            if kind != "table" || owner != name || sql.as_deref() != Some(HISTORY_SQL) {
                return Err(Failure::new(500, "schema_mismatch", "incompatible history metadata"));
            }
            continue;
        }
        let expected = expected.iter().find(|(n, _)| n == &name);
        let expected_kind = expected.map(|(_, ddl)| {
            if ddl.starts_with("CREATE TABLE") {
                "table"
            } else {
                "index"
            }
        });
        if Some(kind.as_str()) != expected_kind
            || (kind == "table" && owner != name)
            || expected.map(|(_, ddl)| ddl.as_str()) != sql.as_deref()
        {
            return Err(Failure::new(
                500,
                "schema_mismatch",
                format!("unmanaged or incompatible schema object: {name}"),
            ));
        }
        found.insert(name);
    }
    for (name, _) in expected {
        if !found.contains(name)
            && !(allow_missing_metadata
                && [MIGRATIONS_TABLE, BACKFILL_TABLE, TOMBSTONES_TABLE].contains(&name.as_str()))
        {
            return Err(Failure::new(
                500,
                "schema_mismatch",
                format!("missing migration schema object: {name}"),
            ));
        }
    }
    Ok(())
}

fn check_existing_keys(connection: &Connection, table: &Table) -> Result<(), Failure> {
    let mut statement = connection
        .prepare("SELECT transition_name, params FROM ral_internal_operations WHERE table_name = ?1")
        .map_err(database_error)?;
    let mut rows = statement.query([table.name]).map_err(database_error)?;
    while let Some(row) = rows.next().map_err(database_error)? {
        let name: String = row.get(0).map_err(database_error)?;
        let bytes: Vec<u8> = row.get(1).map_err(database_error)?;
        let transition = table
            .transitions
            .iter()
            .find(|transition| transition.keyed && transition.name == name)
            .ok_or_else(|| {
                Failure::new(
                    500,
                    "schema_mismatch",
                    "old keyed transition is absent from new program",
                )
            })?;
        if bytes.len() != transition.params.len() * 8 {
            return Err(Failure::new(
                500,
                "schema_mismatch",
                "old keyed argument vector differs from new signature",
            ));
        }
        for (slot, field) in transition.params.iter().enumerate() {
            // Old DBs did not persist parameter type versions. Enum ordinals
            // cannot be certified against the deployed source: refuse them.
            if matches!(&field.kind, Kind::Enum(_)) {
                return Err(Failure::new(
                    500,
                    "schema_mismatch",
                    "old keyed enum argument identity cannot be attested",
                ));
            }
            let value = i64::from_be_bytes(bytes[slot * 8..(slot + 1) * 8].try_into().expect("8 bytes"));
            let (min, max) = bounds(&field.kind);
            if value < min || value > max {
                return Err(Failure::new(
                    500,
                    "schema_mismatch",
                    "old keyed argument no longer has the same valid range",
                ));
            }
        }
    }
    Ok(())
}
/// Independent outbox ABI cutover when the application has no table evolution.
/// Empty legacy outboxes may be replaced; old event producer authority cannot
/// be reconstructed and is never synthesized from a target row or caller.
pub(super) fn migrate_outbox(
    connection: &mut Connection,
    schema: &Schema,
    presented: Option<&str>,
) -> Result<(), Failure> {
    if !schema.evolutions.is_empty() || !schema.definitions.iter().any(|(name, _)| name == OUTBOX_TABLE) {
        return Err(Failure::new(
            400,
            "invalid_operation",
            "outbox-only upgrade requires a declared outbox and no table migration",
        ));
    }
    let tx = connection
        .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
        .map_err(database_error)?;
    require_generation(&tx, presented)?;
    if schema.check(&tx).is_ok() {
        return tx
            .commit()
            .map_err(|e| Failure::new(500, "outcome_unknown", format!("outbox status commit uncertain: {e}")));
    }
    let mut expected = schema.definitions.clone();
    let (_, ddl) = expected
        .iter_mut()
        .find(|(name, _)| name == OUTBOX_TABLE)
        .expect("checked outbox");
    *ddl = LEGACY_OUTBOX_SQL.into();
    check_objects(&tx, &expected, false)?;
    if let Some(version) = schema.version {
        let actual: i64 = tx
            .query_row("PRAGMA user_version", [], |row| row.get(0))
            .map_err(database_error)?;
        if actual != version {
            return Err(Failure::new(
                500,
                "schema_mismatch",
                "outbox migration schema version differs",
            ));
        }
    }
    let count: i64 = tx
        .query_row("SELECT count(*) FROM ral_internal_outbox", [], |row| row.get(0))
        .map_err(database_error)?;
    if count != 0 {
        return Err(Failure::new(
            500,
            "schema_mismatch",
            "legacy outbox lacks immutable producer/source provenance",
        ));
    }
    tx.execute_batch(&format!("DROP TABLE {}; {}", quoted(OUTBOX_TABLE), OUTBOX_SCHEMA))
        .map_err(database_error)?;
    schema.check(&tx)?;
    tx.commit().map_err(|e| {
        Failure::new(
            500,
            "outcome_unknown",
            format!("outbox migration commit uncertain: {e}"),
        )
    })
}

/// Each invocation commits at most one bounded batch. Reinvoke until it reports completion.
/// Application servers refuse intermediate schemas, including after process death.
pub(super) fn migrate(
    connection: &mut Connection,
    schema: &Schema,
    tables: &[Table],
    presented: Option<&str>,
) -> Result<bool, Failure> {
    if schema.evolutions.is_empty() {
        return Err(Failure::new(400, "invalid_input", "no source-declared migration"));
    }
    let tx = connection
        .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
        .map_err(database_error)?;
    require_generation(&tx, presented)?;
    let all_new = expected_objects(schema, tables, schema.evolutions, false);
    if check_objects(&tx, &all_new, false).is_ok() && check_completed(&tx, schema, tables).is_ok() {
        tx.commit().map_err(|e| {
            Failure::new(
                500,
                "outcome_unknown",
                format!("migration status commit uncertain: {e}"),
            )
        })?;
        return Ok(true);
    }
    let mut old = expected_objects(schema, tables, schema.evolutions, true);
    let outbox_layout = if let Some((_, ddl)) = old.iter_mut().find(|(name, _)| name == OUTBOX_TABLE) {
        let actual: String = tx
            .query_row("SELECT sql FROM sqlite_schema WHERE name = ?1", [OUTBOX_TABLE], |r| {
                r.get(0)
            })
            .map_err(database_error)?;
        if actual == OUTBOX_SCHEMA {
            *ddl = OUTBOX_SCHEMA.into();
        }
        actual
    } else {
        String::new()
    };
    let metadata: i64 = tx
        .query_row(
            "SELECT count(*) FROM sqlite_schema WHERE name = ?1",
            [MIGRATIONS_TABLE],
            |r| r.get(0),
        )
        .map_err(database_error)?;
    if metadata == 0 {
        let old_version = schema.evolutions[0].previous_version.unwrap_or(0);
        if schema
            .evolutions
            .iter()
            .any(|e| e.previous_version.unwrap_or(0) != old_version)
            || tx
                .query_row("PRAGMA user_version", [], |r| r.get::<_, i64>(0))
                .map_err(database_error)?
                != old_version
        {
            return Err(Failure::new(
                500,
                "schema_mismatch",
                "previous schema version differs from source declaration",
            ));
        }
        check_objects(&tx, &old, true)?;
        if schema.definitions.iter().any(|(name, _)| *name == OPERATIONS_TABLE) {
            for table in tables {
                check_existing_keys(&tx, table)?;
            }
        }
        tx.execute_batch(MIGRATIONS_SQL).map_err(database_error)?;
        tx.execute_batch(BACKFILL_SQL).map_err(database_error)?;
        if !schema.retentions.is_empty() {
            tx.execute_batch(TOMBSTONES_SQL).map_err(database_error)?;
        }
        for evolution in schema.evolutions {
            let table = tables
                .iter()
                .find(|t| t.name == evolution.table)
                .expect("validated evolution");
            tx.execute(
                "INSERT INTO ral_internal_migrations VALUES (?1, ?2, 0, -1)",
                rusqlite::params![table.name, signature(schema, table, evolution)],
            )
            .map_err(database_error)?;
        }
        tx.commit()
            .map_err(|e| Failure::new(500, "outcome_unknown", format!("migration start commit uncertain: {e}")))?;
        return Ok(false);
    }
    // Every phase transition, schema change and row batch is enclosed in one IMMEDIATE transaction.
    for evolution in schema.evolutions {
        let table = tables
            .iter()
            .find(|t| t.name == evolution.table)
            .expect("validated evolution");
        let phase: (String, i64, i64) = tx
            .query_row(
                "SELECT signature, phase, cursor FROM ral_internal_migrations WHERE table_name = ?1",
                [table.name],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .map_err(database_error)?;
        if phase.0 != signature(schema, table, evolution) || ![0, 1].contains(&phase.1) {
            return Err(Failure::new(
                500,
                "schema_mismatch",
                "migration signature or phase differs",
            ));
        }
        if phase.1 == 1 {
            if let Some((_, ddl)) = all_new.iter().find(|(name, _)| name == table.name) {
                old.iter_mut()
                    .find(|(name, _)| name == table.name)
                    .expect("target table")
                    .1
                    .clone_from(ddl);
            }
            for (name, ddl) in &all_new {
                if name.starts_with(&format!("ral_unique_{}_", table.name))
                    || name.starts_with(&format!("ral_index_{}_", table.name))
                {
                    if let Some(existing) = old.iter_mut().find(|(entry, _)| entry == name) {
                        existing.1.clone_from(ddl);
                    } else {
                        old.push((name.clone(), ddl.clone()));
                    }
                }
            }
            old.retain(|(name, _)| {
                !(name.starts_with(&format!("ral_unique_{}_", table.name))
                    || name.starts_with(&format!("ral_index_{}_", table.name)))
                    || all_new.iter().any(|(entry, _)| entry == name)
            });
            continue;
        }
        check_objects(&tx, &old, false)?;
        let mut cols = String::from("\"id\"");
        for field in evolution.previous {
            cols.push_str(&format!(", {}", quoted(field.name)));
        }
        let select = format!(
            "SELECT {cols} FROM {} WHERE \"id\" > ?1 ORDER BY \"id\" LIMIT 128",
            quoted(table.name)
        );
        let mut statement = tx.prepare(&select).map_err(database_error)?;
        let mut rows = statement.query([phase.2]).map_err(database_error)?;
        let mut last = phase.2;
        let mut copied = 0;
        while let Some(row) = rows.next().map_err(database_error)? {
            let id: i64 = row.get(0).map_err(database_error)?;
            if id < 0 {
                return Err(Failure::internal("negative id in old table"));
            }
            let old_values: Vec<i64> = (0..evolution.previous.len())
                .map(|i| row.get(i + 1).map_err(database_error))
                .collect::<Result<_, _>>()?;
            let output = mapped_row(table, evolution, &old_values)?;
            tx.execute(
                "INSERT INTO ral_internal_backfill VALUES (?1, ?2, ?3, ?4)",
                rusqlite::params![table.name, id, blob(&old_values), blob(&output)],
            )
            .map_err(database_error)?;
            last = id;
            copied += 1;
        }
        drop(rows);
        drop(statement);
        if copied != 0 {
            tx.execute(
                "UPDATE ral_internal_migrations SET cursor = ?2 WHERE table_name = ?1",
                rusqlite::params![table.name, last],
            )
            .map_err(database_error)?;
            tx.commit()
                .map_err(|e| Failure::new(500, "outcome_unknown", format!("backfill commit uncertain: {e}")))?;
            return Ok(false);
        }
        // A writer may change an already staged row or insert below the scan
        // cursor. Reconcile under the same SQLite writer lock before cutover;
        // never treat a single empty tail batch as proof of completion.
        let delete_missing = format!(
            "SELECT b.id FROM ral_internal_backfill AS b WHERE b.table_name = ?1 \
            AND NOT EXISTS (SELECT 1 FROM {} AS old WHERE old.\"id\" = b.id) LIMIT 128",
            quoted(table.name)
        );
        let mut obsolete = tx.prepare(&delete_missing).map_err(database_error)?;
        let missing = obsolete
            .query_map([table.name], |r| r.get::<_, i64>(0))
            .map_err(database_error)?
            .collect::<Result<Vec<_>, _>>()
            .map_err(database_error)?;
        drop(obsolete);
        if !missing.is_empty() {
            for id in missing {
                tx.execute(
                    "DELETE FROM ral_internal_backfill WHERE table_name = ?1 AND id = ?2",
                    rusqlite::params![table.name, id],
                )
                .map_err(database_error)?;
            }
            tx.commit().map_err(|e| {
                Failure::new(
                    500,
                    "outcome_unknown",
                    format!("backfill reconciliation commit uncertain: {e}"),
                )
            })?;
            return Ok(false);
        }
        let old_values_query = format!("SELECT {cols} FROM {} ORDER BY \"id\"", quoted(table.name));
        let mut verify = tx.prepare(&old_values_query).map_err(database_error)?;
        let mut rows = verify.query([]).map_err(database_error)?;
        let mut changes = 0usize;
        while let Some(row) = rows.next().map_err(database_error)? {
            let id: i64 = row.get(0).map_err(database_error)?;
            let current = (0..evolution.previous.len())
                .map(|i| row.get::<_, i64>(i + 1).map_err(database_error))
                .collect::<Result<Vec<_>, _>>()?;
            let saved: Option<Vec<u8>> = tx
                .query_row(
                    "SELECT old FROM ral_internal_backfill WHERE table_name = ?1 AND id = ?2",
                    rusqlite::params![table.name, id],
                    |r| r.get(0),
                )
                .optional()
                .map_err(database_error)?;
            let raw = blob(&current);
            if saved.as_deref() != Some(raw.as_slice()) {
                let output = mapped_row(table, evolution, &current)?;
                tx.execute(
                    "INSERT INTO ral_internal_backfill VALUES (?1, ?2, ?3, ?4) \
                    ON CONFLICT (table_name, id) DO UPDATE SET old=excluded.old, new=excluded.new",
                    rusqlite::params![table.name, id, raw, blob(&output)],
                )
                .map_err(database_error)?;
                changes += 1;
                if changes == 128 {
                    break;
                }
            }
        }
        drop(rows);
        drop(verify);
        if changes != 0 {
            tx.commit().map_err(|e| {
                Failure::new(
                    500,
                    "outcome_unknown",
                    format!("backfill reconciliation commit uncertain: {e}"),
                )
            })?;
            return Ok(false);
        }
        let count: i64 = tx
            .query_row(&format!("SELECT count(*) FROM {}", quoted(table.name)), [], |r| {
                r.get(0)
            })
            .map_err(database_error)?;
        let staged: i64 = tx
            .query_row(
                "SELECT count(*) FROM ral_internal_backfill WHERE table_name = ?1",
                [table.name],
                |r| r.get(0),
            )
            .map_err(database_error)?;
        if count != staged {
            return Err(Failure::internal(
                "backfill keyset changed during locked reconciliation",
            ));
        }
        if schema.definitions.iter().any(|(name, _)| *name == OPERATIONS_TABLE) {
            check_existing_keys(&tx, table)?;
        }
        let ddl = schema
            .definitions
            .iter()
            .find(|(name, _)| name == table.name)
            .ok_or_else(|| Failure::internal("missing migrated table descriptor"))?
            .1
            .as_str();
        tx.execute_batch("PRAGMA defer_foreign_keys = ON")
            .map_err(database_error)?;
        tx.execute_batch(&format!("DROP TABLE {}; {ddl}", quoted(table.name)))
            .map_err(database_error)?;
        let mut columns = String::from("\"id\"");
        for field in table.fields {
            columns.push_str(&format!(", {}", quoted(field.name)));
        }
        let placeholders = (1..=table.fields.len() + 1)
            .map(|i| format!("?{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let insert = format!("INSERT INTO {} ({columns}) VALUES ({placeholders})", quoted(table.name));
        let mut staged_rows = tx
            .prepare("SELECT id, new FROM ral_internal_backfill WHERE table_name = ?1 ORDER BY id")
            .map_err(database_error)?;
        let mut rows = staged_rows.query([table.name]).map_err(database_error)?;
        while let Some(row) = rows.next().map_err(database_error)? {
            let id: i64 = row.get(0).map_err(database_error)?;
            let payload: Vec<u8> = row.get(1).map_err(database_error)?;
            let values = unpack(&payload, table.fields.len())?;
            validate_row(table, &values)?;
            tx.execute(&insert, params_from_iter(std::iter::once(id).chain(values)))
                .map_err(database_error)?;
        }
        drop(rows);
        drop(staged_rows);
        for (name, ddl) in &schema.definitions {
            if (name.starts_with(&format!("ral_index_{}_", table.name))
                || name.starts_with(&format!("ral_unique_{}_", table.name)))
                && ddl.starts_with("CREATE")
            {
                tx.execute_batch(ddl).map_err(database_error)?;
            }
        }
        let invalid: Option<(String, i64)> = tx
            .query_row("PRAGMA foreign_key_check", [], |r| Ok((r.get(0)?, r.get(1)?)))
            .optional()
            .map_err(database_error)?;
        if invalid.is_some() {
            return Err(Failure::new(
                409,
                "constraint_conflict",
                "migration violates a declared foreign key",
            ));
        }
        if schema
            .evolutions
            .last()
            .is_some_and(|last| last.table == evolution.table)
        {
            if outbox_layout == LEGACY_OUTBOX_SQL {
                let pending: i64 = tx
                    .query_row("SELECT count(*) FROM ral_internal_outbox", [], |r| r.get(0))
                    .map_err(database_error)?;
                if pending != 0 {
                    return Err(Failure::new(
                        500,
                        "schema_mismatch",
                        "old outbox events have no attested producer/source provenance",
                    ));
                }
                tx.execute_batch(&format!("DROP TABLE {}; {}", quoted(OUTBOX_TABLE), OUTBOX_SCHEMA))
                    .map_err(database_error)?;
            }
            if let Some(version) = schema.version {
                tx.execute_batch(&format!("PRAGMA user_version = {version}"))
                    .map_err(database_error)?;
            }
        }
        tx.execute("DELETE FROM ral_internal_backfill WHERE table_name = ?1", [table.name])
            .map_err(database_error)?;
        tx.execute(
            "UPDATE ral_internal_migrations SET phase = 1 WHERE table_name = ?1",
            [table.name],
        )
        .map_err(database_error)?;
        tx.commit().map_err(|e| {
            Failure::new(
                500,
                "outcome_unknown",
                format!("migration cutover commit uncertain: {e}"),
            )
        })?;
        return Ok(false);
    }
    check_objects(&tx, &all_new, false)?;
    check_completed(&tx, schema, tables)?;
    tx.commit()
        .map_err(|e| Failure::new(500, "outcome_unknown", format!("migration completion uncertain: {e}")))?;
    Ok(true)
}

pub(super) fn retain(
    connection: &mut Connection,
    schema: &Schema,
    tables: &[Table],
    table_name: &str,
    now: i64,
    presented: Option<&str>,
) -> Result<usize, Failure> {
    if now < 0 {
        return Err(Failure::new(
            400,
            "invalid_input",
            "absolute timestamp must be nonnegative",
        ));
    }
    let policy = schema
        .retentions
        .iter()
        .find(|p| p.table == table_name)
        .ok_or_else(|| Failure::new(400, "invalid_input", "no source-declared retention policy"))?;
    let table = tables
        .iter()
        .find(|t| t.name == policy.table)
        .expect("validated retention");
    let tx = connection
        .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
        .map_err(database_error)?;
    schema.check(&tx)?;
    require_generation(&tx, presented)?;
    let query = format!(
        "SELECT \"id\" FROM {} WHERE {} <= ?1 AND {} = 0 ORDER BY \"id\" LIMIT 128",
        quoted(table.name),
        quoted(table.fields[policy.expires].name),
        quoted(table.fields[policy.hold].name)
    );
    let mut statement = tx.prepare(&query).map_err(database_error)?;
    let ids = statement
        .query_map([now], |r| r.get::<_, i64>(0))
        .map_err(database_error)?
        .collect::<Result<Vec<_>, _>>()
        .map_err(database_error)?;
    drop(statement);
    let row_sql = TableSql::new(table);
    let delete = format!("DELETE FROM {} WHERE \"id\" = ?1", quoted(table.name));
    for &id in &ids {
        let values = read_row(&tx, table, &row_sql, id)?;
        validate_row(table, &values)?;
        if values[policy.expires] > now || values[policy.hold] != 0 {
            return Err(Failure::internal("retention predicate changed"));
        }
        tx.execute(
            "INSERT INTO ral_internal_retained_ids (table_name, id) VALUES (?1, ?2)",
            rusqlite::params![table.name, id],
        )
        .map_err(database_error)?;
        tx.execute(&delete, [id]).map_err(database_error)?;
    }
    tx.commit()
        .map_err(|e| Failure::new(500, "outcome_unknown", format!("retention commit uncertain: {e}")))?;
    Ok(ids.len())
}

/// Only an explicitly restored history has a generation. Legacy DBs keep their old wire ABI.
pub fn history_generation(connection: &Connection) -> Result<Option<String>, String> {
    let ddl: Option<String> = connection
        .query_row(
            "SELECT sql FROM sqlite_schema WHERE type = 'table' AND name = ?1",
            [HISTORY_TABLE],
            |r| r.get(0),
        )
        .optional()
        .map_err(|e| e.to_string())?;
    let Some(ddl) = ddl else {
        return Ok(None);
    };
    if ddl != HISTORY_SQL {
        return Err("incompatible history schema".into());
    }
    let count: i64 = connection
        .query_row("SELECT count(*) FROM ral_internal_history", [], |r| r.get(0))
        .map_err(|e| e.to_string())?;
    if count != 1 {
        return Err("history generation is missing or ambiguous".into());
    }
    let generation: String = connection
        .query_row("SELECT generation FROM ral_internal_history WHERE slot = 1", [], |r| {
            r.get(0)
        })
        .map_err(|e| e.to_string())?;
    Ok(Some(generation))
}

pub(super) fn require_generation(connection: &Connection, presented: Option<&str>) -> Result<(), Failure> {
    if let Some(expected) = history_generation(connection).map_err(Failure::internal)? {
        match presented {
            None => return Err(Failure::new(428, "history_required", "history generation is required")),
            Some(value) if value != expected => {
                return Err(Failure::new(409, "history_mismatch", "history generation differs"))
            }
            _ => (),
        }
    } else if presented.is_some() {
        return Err(Failure::new(
            409,
            "history_mismatch",
            "legacy history has no generation",
        ));
    }
    Ok(())
}
