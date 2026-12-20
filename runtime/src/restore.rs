//! Restore into a *new* destination, never overwrite the live database in place.
use super::*;
use std::fs::{self, OpenOptions};
use std::path::Path;

pub(super) fn restore(
    backup: &Path,
    destination: &Path,
    generation: &str,
    schema: &Schema,
    tables: &[Table],
) -> Result<(), String> {
    if generation.len() < 16
        || generation.len() > 128
        || !generation
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    {
        return Err("restore requires a distinct operator-provided 16–128 byte ASCII generation".into());
    }
    if destination.exists() {
        return Err("restore destination already exists; never replace a live history".into());
    }
    if backup == destination {
        return Err("source and destination must differ".into());
    }
    let source = open_database(backup, false).map_err(|e| e.to_string())?;
    // Reserve a same-directory staging file; hard_link below publishes without replacing
    // any existing target, even if another process raced the initial exists check.
    let nonce: String = source
        .query_row("SELECT hex(randomblob(16))", [], |r| r.get(0))
        .map_err(|e| e.to_string())?;
    let filename = destination
        .file_name()
        .ok_or("restore destination needs a filename")?
        .to_string_lossy();
    let staging = destination.with_file_name(format!(".{filename}.ral-restore-{nonce}"));
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&staging)
        .map_err(|e| format!("cannot create restore staging file: {e}"))?;
    let result = (|| -> Result<(), String> {
        let mut target = open_database(&staging, false).map_err(|e| e.to_string())?;
        {
            let backup = rusqlite::backup::Backup::new(&source, &mut target).map_err(|e| e.to_string())?;
            backup
                .run_to_completion(128, Duration::from_millis(10), None)
                .map_err(|e| format!("SQLite backup failed: {e}"))?;
        }
        let previous = evolution::history_generation(&target)?;
        if previous.as_deref() == Some(generation) {
            return Err("restore generation must differ from backup history".into());
        }
        if schema.check(&target).is_err() {
            if schema.evolutions.is_empty() {
                return Err("backup schema incompatible; declare and run an explicit migration".into());
            }
            while !evolution::migrate(&mut target, schema, tables, previous.as_deref()).map_err(|e| e.to_string())? {}
            schema.check(&target).map_err(|e| e.to_string())?;
        }
        // Work/inbox/outbox form one copied SQLite history; unfinished leases
        // are rebound atomically with the new generation below. Old etcd leases
        // select disjoint history-scoped keys, and copied fence maxima reset.
        // Filesystem publication still needs a separate recovery protocol.
        let mut metadata = target
            .prepare("SELECT name FROM sqlite_schema WHERE type = 'table' AND name LIKE 'ral_internal_%'")
            .map_err(|e| e.to_string())?;
        let mut names = metadata.query([]).map_err(|e| e.to_string())?;
        while let Some(row) = names.next().map_err(|e| e.to_string())? {
            let name: String = row.get(0).map_err(|e| e.to_string())?;
            if ![
                "ral_internal_operations",
                evolution::MIGRATIONS_TABLE,
                evolution::BACKFILL_TABLE,
                evolution::TOMBSTONES_TABLE,
                evolution::HISTORY_TABLE,
                "ral_internal_snapshots",
                "ral_internal_audit",
                FENCES_TABLE,
                security::SESSIONS_TABLE,
                security::REVOCATIONS_TABLE,
                security::CHALLENGES_TABLE,
                security::CAPABILITIES_TABLE,
                security::CREDENTIALS_TABLE,
                super::MULTI_OPERATIONS_TABLE,
                super::INBOX_TABLE,
                super::OUTBOX_TABLE,
                "ral_internal_queue",
                "ral_internal_jobs",
            ]
            .contains(&name.as_str())
            {
                return Err(format!(
                    "restore requires a generation-aware recovery protocol for {name}"
                ));
            }
        }
        drop(names);
        drop(metadata);
        {
            let tx = target
                .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
                .map_err(|e| e.to_string())?;
            if previous.is_none() {
                tx.execute_batch(evolution::HISTORY_SQL).map_err(|e| e.to_string())?;
            }
            tx.execute("INSERT INTO ral_internal_history (slot, generation) VALUES (1, ?1) ON CONFLICT(slot) DO UPDATE SET generation = excluded.generation", [generation]).map_err(|e| e.to_string())?;
            work::rebind_restored_history(&tx, schema, generation)?;
            if schema.security_required {
                security::invalidate_after_restore(&tx).map_err(|e| e.to_string())?;
            }
            if !schema.catalog.tables.is_empty() {
                tx.execute("DELETE FROM ral_internal_snapshots", [])
                    .map_err(|e| e.to_string())?;
            }
            if tables
                .iter()
                .any(|table| table.transitions.iter().any(|transition| transition.fence.is_some()))
            {
                tx.execute("DELETE FROM ral_internal_fences", [])
                    .map_err(|e| e.to_string())?;
            }
            // Generation and all copied application/ledger state become visible
            // together; unknown auxiliary authority is refused above.
            tx.commit()
                .map_err(|e| format!("restore history commit uncertain; destination unpublished: {e}"))?;
        }
        // The published inode must be self-contained; do not hard-link an
        // image whose committed state lives only in a staging -wal sidecar.
        let journal: String = target
            .query_row("PRAGMA journal_mode = DELETE", [], |row| row.get(0))
            .map_err(|e| format!("cannot checkpoint restored WAL: {e}"))?;
        if journal != "delete" {
            return Err("restored database did not switch to self-contained rollback journal".into());
        }
        schema.check(&target).map_err(|e| e.to_string())?;
        if evolution::history_generation(&target)?.as_deref() != Some(generation) {
            return Err("restored generation not durable in staged image".into());
        }
        drop(target);
        fs::File::open(&staging)
            .and_then(|f| f.sync_all())
            .map_err(|e| format!("cannot sync restored database: {e}"))?;
        fs::hard_link(&staging, destination).map_err(|e| format!("cannot atomically publish restored history: {e}"))?;
        let parent = destination
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        fs::File::open(parent)
            .and_then(|f| f.sync_all())
            .map_err(|e| format!("restore published; directory sync uncertain: {e}"))?;
        Ok(())
    })();
    let _ = fs::remove_file(&staging);
    result
}
