#!/usr/bin/env python3
"""Native SQLite/HTTP regression for generated examples/durable-orders.ral.

Run only after integration: python3 tests/smoke/durable_smoke.py PATH_TO_COMPILED_APP
A process exit after claim/checkpoint is a crash boundary, not a simulated DB.
SIGKILL after an observed acknowledgement checks restart and persisted receipts;
it does not claim to simulate loss of a response after COMMIT or power loss.
"""
import json
import os
from pathlib import Path
import secrets
import sqlite3
import signal
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request


def main(app):
    with tempfile.TemporaryDirectory(prefix="ral-durable-") as tmp:
        db = str(Path(tmp) / "orders.sqlite")
        # Work-only programs require live scoped authority. Keep the token
        # in this private file, never inside a queue message or diagnostic.
        token = secrets.token_urlsafe(32)
        credentials = Path(tmp) / "credentials.json"
        fd = os.open(credentials, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(fd, "w") as config:
            json.dump({"credentials": [{"token": token, "subject": 0, "tenant": 0,
                                        "role": 1, "expires": int(time.time()) + 3600}]}, config)
        os.environ["RAL_AUTH_FILE"] = str(credentials)
        os.environ["RAL_AUTH_TOKEN"] = token
        os.environ.pop("RAL_HISTORY_GENERATION", None)
        subprocess.run([app, "init", db], check=True)
        without_credentials = {key: value for key, value in os.environ.items()
                               if key not in ("RAL_AUTH_FILE", "RAL_AUTH_TOKEN")}
        refused = subprocess.run([app, "serve", db, "127.0.0.1:0"],
                                 env=without_credentials, capture_output=True, text=True, timeout=5)
        assert refused.returncode != 0, (refused.stdout, refused.stderr)

        def call(route, data, expected_error=None, bearer=None, on=None):
            result = subprocess.run([app, "call", on or db, route, json.dumps(data, separators=(",", ":"))],
                                    capture_output=True, text=True, timeout=12,
                                    env=dict(os.environ, RAL_AUTH_TOKEN=bearer or token))
            if expected_error:
                assert result.returncode != 0 and expected_error in result.stderr, (route, result.stderr)
                return None
            assert result.returncode == 0, (route, result.stdout, result.stderr)
            return json.loads(result.stdout)

        call("/Orders/1", {"stock": 100, "reserved": 0, "completed": 0})
        call("/Dispatch/2", {"published": 0})
        due = int(time.time() * 1000) - 1000
        q = "/_work/Incoming/"
        j = "/_work/Fulfillment/"
        enqueue = {"id": 1, "key": "tenant-a-order-1", "target_id": 1,
                   "payload": 2, "version": 1, "due_at_ms": due}
        assert call(q + "enqueue", enqueue)["duplicate"] is False
        assert call(q + "enqueue", enqueue)["duplicate"] is True
        call(q + "enqueue", dict(enqueue, payload=3), "message_conflict")
        call(q + "enqueue", dict(enqueue, id=3, version=2), "message_version")
        call(q + "enqueue", dict(enqueue, id=2, payload=3), None)
        # A real serving process dies after returning the claim, before any
        # application effect. A fresh process must recover the durable lease.
        receiver = subprocess.Popen([app, "serve", db, "127.0.0.1:0"],
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            address = receiver.stdout.readline().strip()
            assert address.startswith("127.0.0.1:"), address
            request = urllib.request.Request("http://" + address + q + "claim",
                                             data=b'{"lease_ms":30}',
                                             headers={"Content-Type": "application/json",
                                                      "Authorization": "Bearer " + token}, method="POST")
            with urllib.request.urlopen(request, timeout=8) as response:
                first = json.load(response)
            assert first["id"] == 1 and first["attempt"] == 1
            assert call(q + "claim", {"lease_ms": 30}) is None  # same key held
        finally:
            receiver.kill()
            receiver.wait(timeout=8)
        # The persisted wall lease expires; a new worker receives the message.
        time.sleep(0.07)
        second = call(q + "claim", {"lease_ms": 2500})
        assert second["id"] == 1 and second["token"] > first["token"]
        call(q + "ack", {"id": 1, "token": first["token"], "history": first["history"]}, "stale_claim")
        assert call(q + "status", {"id": 1})["state"] == "leased"
        assert call(q + "ack", {"id": 1, "token": second["token"], "history": second["history"]})["state"] == "acked"
        call(q + "ack", {"id": 1, "token": second["token"], "history": second["history"]}, "stale_claim")
        assert call(q + "status", {"id": 1})["state"] == "acked"
        third = call(q + "claim", {"lease_ms": 2500})
        assert third["id"] == 2
        call(q + "nack", {"id": 2, "token": third["token"], "history": third["history"], "delay_ms": 90})
        assert call(q + "claim", {"lease_ms": 2500}) is None
        time.sleep(0.11)
        fourth = call(q + "claim", {"lease_ms": 2500})
        assert fourth["id"] == 2 and fourth["attempt"] == 2
        call(q + "ack", {"id": 2, "token": fourth["token"], "history": fourth["history"]})
        # Exhaustion moves the head of a key to dead-letter without applying
        # its transition; the following message becomes eligible.
        call(q + "enqueue", dict(enqueue, id=6, key="dead-key", payload=1))
        call(q + "enqueue", dict(enqueue, id=7, key="dead-key", payload=1))
        for attempt in range(3):
            failed = call(q + "claim", {"lease_ms": 2500})
            assert failed["id"] == 6 and failed["attempt"] == attempt + 1
            call(q + "nack", {"id": 6, "token": failed["token"], "history": failed["history"], "delay_ms": 0})
        assert call(q + "status", {"id": 6})["state"] == "dead"
        next_message = call(q + "claim", {"lease_ms": 2500})
        assert next_message["id"] == 7
        call(q + "nack", {"id": 7, "token": next_message["token"], "history": next_message["history"], "delay_ms": 60000})
        # Explicit checkpoint persists across worker-process death; the next
        # worker resumes the checkpoint, not the original scheduled input.
        call(j + "schedule", {"id": 4, "target_id": 1, "checkpoint": 1, "due_at_ms": due})
        claim = call(j + "claim", {"lease_ms": 30})
        call(j + "checkpoint", {"id": 4, "token": claim["token"], "history": claim["history"], "checkpoint": 5})
        time.sleep(0.07)
        resumed = call(j + "claim", {"lease_ms": 2500})
        assert resumed["checkpoint"] == 5 and resumed["token"] > claim["token"]
        call(j + "finish", {"id": 4, "token": claim["token"], "history": claim["history"]}, "stale_claim")
        assert call(j + "finish", {"id": 4, "token": resumed["token"], "history": resumed["history"]})["state"] == "done"
        call(j + "request_compensation", {"id": 4})
        compensation = call(j + "claim", {"lease_ms": 2500})
        assert compensation["state"] == "compensating_lease"
        assert call(j + "compensate", {"id": 4, "token": compensation["token"], "history": compensation["history"]})["state"] == "compensated"
        call(j + "compensate", {"id": 4, "token": compensation["token"], "history": compensation["history"]}, "stale_claim")
        # A scoped worker may claim, but live revocation in the next write
        # transaction denies its effect even while its local lease is valid.
        capability = call("/ral/capability", {
            "resource": "Orders", "row_id": 1, "action": "write", "seconds": 300
        })["capability"]
        call(q + "enqueue", dict(enqueue, id=8, payload=1, key="revoked-worker"))
        revoked_claim = call(q + "claim", {"lease_ms": 2500}, bearer=capability)
        assert revoked_claim["id"] == 8
        call("/ral/capability/revoke", {"capability": capability})
        call(q + "ack", {"id": 8, "token": revoked_claim["token"],
                         "history": revoked_claim["history"]}, "unauthorized", bearer=capability)
        call(q + "nack", {"id": 8, "token": revoked_claim["token"],
                          "history": revoked_claim["history"], "delay_ms": 60000})
        # One actual server process dies after an observed committed queue ack.
        # Persistence and the inbox receipt remain authoritative on restart.
        server = subprocess.Popen([app, "serve", db, "127.0.0.1:0"], stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, text=True)
        try:
            address = server.stdout.readline().strip()
            assert address.startswith("127.0.0.1:"), address
            call(q + "enqueue", dict(enqueue, id=5, payload=1, key="new-order"))
            claimed = call(q + "claim", {"lease_ms": 2500})
            request = urllib.request.Request("http://" + address + q + "ack",
                                             data=json.dumps({"id": 5, "token": claimed["token"], "history": claimed["history"]}).encode(),
                                             headers={"Content-Type": "application/json",
                                                      "Authorization": "Bearer " + token}, method="POST")
            with urllib.request.urlopen(request, timeout=8) as response:
                assert json.load(response)["state"] == "acked"
            os.kill(server.pid, signal.SIGKILL)
            server.wait(timeout=8)
            assert call(q + "status", {"id": 5})["state"] == "acked"
            assert call(q + "claim", {"lease_ms": 2500}) is None
        finally:
            if server.poll() is None:
                server.kill()
                server.wait(timeout=8)
        # At most one committed application of each acknowledged message.
        # reserve(2)+reserve(3)+reserve(1)-complete(5)+reverse(5)
        # leaves stock=99, reserved=1, completed=0.
        with sqlite3.connect(db) as connection:
            assert connection.execute('SELECT stock,reserved,completed FROM "Orders" WHERE id=1').fetchone() == (99, 1, 0)
            assert connection.execute("SELECT count(*) FROM ral_internal_inbox WHERE event_id LIKE 'q/Incoming/%'").fetchone() == (3,)
            assert connection.execute("SELECT count(*) FROM ral_internal_inbox WHERE event_id LIKE 'j/Fulfillment/%'").fetchone() == (1,)
            assert connection.execute("SELECT count(*) FROM ral_internal_inbox WHERE event_id LIKE 'c/Fulfillment/%'").fetchone() == (1,)
        # State and outbox publication; the durable worker moves the exact event envelope into
        # its durable queue and marks source delivered in the same transaction.
        outbox_event = "order-event-9"
        event_payload = json.dumps(dict(enqueue, id=9, key="outbox-order", payload=1),
                                   separators=(",", ":"))
        call("/transactions/publish", {
            "key": "publish-order-9",  # gitleaks:allow (idempotency key, not a secret)
            "rows": {"order": 1, "dispatch": 2},
            "args": {"q": 1},
            "outbox": {"id": outbox_event, "payload": event_payload},
        })
        assert call(q + "from_outbox", {"event_id": outbox_event})["duplicate"] is False
        assert call(q + "from_outbox", {"event_id": outbox_event})["duplicate"] is True
        with sqlite3.connect(db) as connection:
            before_ack_audit = connection.execute("SELECT count(*) FROM ral_internal_audit").fetchone()[0]
            before_ack_inbox = connection.execute(
                "SELECT count(*) FROM ral_internal_inbox WHERE event_id LIKE 'q/Incoming/%'").fetchone()[0]
        published = call(q + "claim", {"lease_ms": 2500})
        assert published["id"] == 9
        call(q + "ack", {"id": 9, "token": published["token"], "history": published["history"]})
        with sqlite3.connect(db) as connection:
            assert connection.execute("SELECT delivered FROM ral_internal_outbox WHERE event_id=?",
                                      (outbox_event,)).fetchone() == (1,)
            assert connection.execute('SELECT stock,reserved,completed FROM "Orders" WHERE id=1').fetchone() == (98, 2, 0)
            assert connection.execute("SELECT count(*) FROM ral_internal_audit").fetchone() == (before_ack_audit + 1,)
            assert connection.execute(
                "SELECT count(*) FROM ral_internal_inbox WHERE event_id LIKE 'q/Incoming/%'").fetchone() == (before_ack_inbox + 1,)
        # A cancellation while leased prevents both a checkpoint and effect;
        # heartbeat cannot turn a cancelled claim into authority to finish.
        call(j + "schedule", {"id": 11, "target_id": 1, "checkpoint": 1, "due_at_ms": due})
        cancellable = call(j + "claim", {"lease_ms": 2500})
        assert cancellable["id"] == 11
        call(j + "heartbeat", {"id": 11, "token": cancellable["token"],
                               "history": cancellable["history"], "lease_ms": 2500})
        assert call(j + "cancel", {"id": 11})["state"] == "cancel_requested"
        call(j + "heartbeat", {"id": 11, "token": cancellable["token"],
                               "history": cancellable["history"], "lease_ms": 2500}, "invalid_state")
        call(j + "checkpoint", {"id": 11, "token": cancellable["token"],
                                "history": cancellable["history"], "checkpoint": 2}, "invalid_state")
        assert call(j + "stop", {"id": 11, "token": cancellable["token"],
                                "history": cancellable["history"]})["state"] == "cancelled"
        call(j + "finish", {"id": 11, "token": cancellable["token"],
                            "history": cancellable["history"]}, "stale_claim")
        # A periodic job advances its persisted cycle and planned due time
        # without recreating an external timer or duplicating a cycle receipt.
        recurring = "/_work/Recurring/"
        call(recurring + "schedule", {"id": 12, "target_id": 1,
                                      "checkpoint": 0, "due_at_ms": int(time.time() * 1000) - 70000})
        first_cycle = call(recurring + "claim", {"lease_ms": 2500})
        assert first_cycle["id"] == 12 and first_cycle["checkpoint"] == 0
        assert call(recurring + "finish", {"id": 12, "token": first_cycle["token"],
                                          "history": first_cycle["history"]})["cycle"] == 1
        second_cycle = call(recurring + "claim", {"lease_ms": 2500})
        assert second_cycle["id"] == 12 and second_cycle["checkpoint"] == 0
        assert call(recurring + "finish", {"id": 12, "token": second_cycle["token"],
                                          "history": second_cycle["history"]})["cycle"] == 2
        assert call(recurring + "claim", {"lease_ms": 2500}) is None
        # Fault-inject a new migration history generation after two claims. This
        # simulates only the generation fence, not a full backup/restore.
        call(q + "enqueue", dict(enqueue, id=10, key="history-queue", payload=1))
        before_restore = call(q + "claim", {"lease_ms": 2500})
        assert before_restore["id"] == 10
        call(j + "schedule", {"id": 10, "target_id": 1, "checkpoint": 1, "due_at_ms": due})
        job_before_restore = call(j + "claim", {"lease_ms": 2500})
        assert job_before_restore["id"] == 10
        with sqlite3.connect(db) as connection:
            audit_before_history = connection.execute("SELECT count(*) FROM ral_internal_audit").fetchone()[0]
        # Capture a valid SQLite image with both claims still live. The
        # generation tamper below is a separate negative schedule against the
        # original DB and is intentionally not part of this restore source.
        backup = str(Path(tmp) / "backup.sqlite")
        restored = str(Path(tmp) / "restored.sqlite")
        with sqlite3.connect(db) as source, sqlite3.connect(backup) as image:
            source.backup(image)
        with sqlite3.connect(db) as connection:
            connection.execute('CREATE TABLE "ral_internal_history" ("slot" INTEGER PRIMARY KEY CHECK ("slot" = 1), "generation" TEXT NOT NULL CHECK (length("generation") BETWEEN 16 AND 128))')
            connection.execute("INSERT INTO ral_internal_history (slot,generation) VALUES (1,?)",
                               ("history-generation-2",))
        os.environ["RAL_HISTORY_GENERATION"] = "history-generation-2"
        call(q + "ack", {"id": 10, "token": before_restore["token"],
                         "history": before_restore["history"]}, "stale_history")
        call(j + "checkpoint", {"id": 10, "token": job_before_restore["token"],
                                "history": job_before_restore["history"], "checkpoint": 2}, "stale_history")
        with sqlite3.connect(db) as connection:
            assert connection.execute('SELECT stock,reserved,completed FROM "Orders" WHERE id=1').fetchone() == (98, 2, 0)
            assert connection.execute("SELECT count(*) FROM ral_internal_inbox WHERE event_id='q/Incoming/10'").fetchone() == (0,)
            assert connection.execute("SELECT count(*) FROM ral_internal_audit").fetchone() == (audit_before_history,)
            assert connection.execute("SELECT checkpoint FROM ral_internal_jobs WHERE name='Fulfillment' AND id=10").fetchone() == (1,)
        # Real SQLite backup and CLI restore, not merely an injected generation:
        # all unfinished leases must be reclaimed in the new history while
        # copied inbox receipts and outbox delivery remain committed exactly once.
        generation = "restored-work-history-20261124"
        outcome = subprocess.run([app, "restore", backup, restored, generation],
                                 capture_output=True, text=True, timeout=20)
        assert outcome.returncode == 0, outcome.stderr
        with sqlite3.connect(restored) as connection:
            assert connection.execute("SELECT generation FROM ral_internal_history WHERE slot=1").fetchone() == (generation,)
            assert connection.execute("SELECT state,history FROM ral_internal_queue WHERE name='Incoming' AND id=10").fetchone() == ("ready", generation)
            assert connection.execute("SELECT state,history FROM ral_internal_jobs WHERE name='Fulfillment' AND id=10").fetchone() == ("ready", generation)
            prior_inbox = connection.execute("SELECT count(*) FROM ral_internal_inbox").fetchone()[0]
            assert connection.execute("SELECT delivered FROM ral_internal_outbox WHERE event_id=?", (outbox_event,)).fetchone() == (1,)
        os.environ.pop("RAL_HISTORY_GENERATION")
        call(q + "status", {"id": 10}, "history_required", on=restored)
        os.environ["RAL_HISTORY_GENERATION"] = "history-generation-2"
        call(q + "status", {"id": 10}, "history_mismatch", on=restored)
        os.environ["RAL_HISTORY_GENERATION"] = generation
        call(q + "ack", {"id": 10, "token": before_restore["token"],
                         "history": before_restore["history"]}, "stale_history", on=restored)
        call(j + "finish", {"id": 10, "token": job_before_restore["token"],
                            "history": job_before_restore["history"]}, "stale_history", on=restored)
        call(q + "ack", {"id": 9, "token": published["token"],
                         "history": published["history"]}, "stale_history", on=restored)
        call(j + "compensate", {"id": 4, "token": compensation["token"],
                               "history": compensation["history"]}, "stale_history", on=restored)
        call(j + "request_compensation", {"id": 4}, "invalid_state", on=restored)
        assert call(q + "from_outbox", {"event_id": outbox_event}, on=restored)["duplicate"]
        renewed = call(q + "claim", {"lease_ms": 2500}, on=restored)
        assert renewed["id"] == 10 and renewed["history"] == generation and renewed["token"] > before_restore["token"]
        assert call(q + "ack", {"id": 10, "token": renewed["token"], "history": generation}, on=restored)["state"] == "acked"
        # A fresh HTTP worker checkpoints then is SIGKILLed; only its durable
        # checkpoint, not its authority, transfers to a subsequent worker.
        checkpoint_worker = subprocess.Popen([app, "serve", restored, "127.0.0.1:0"],
                                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            address = checkpoint_worker.stdout.readline().strip()
            assert address.startswith("127.0.0.1:"), address
            claimed = call(j + "claim", {"lease_ms": 100}, on=restored)
            assert claimed["id"] == 10 and claimed["checkpoint"] == 1
            request = urllib.request.Request("http://" + address + j + "checkpoint",
                data=json.dumps({"id": 10, "token": claimed["token"], "history": generation,
                                 "checkpoint": 2}).encode(),
                headers={"Content-Type": "application/json", "Authorization": "Bearer " + token,
                         "X-RAL-Generation": generation}, method="POST")
            with urllib.request.urlopen(request, timeout=8) as response:
                assert json.load(response)["checkpoint"] == 2
        finally:
            checkpoint_worker.kill()
            checkpoint_worker.wait(timeout=8)
        time.sleep(0.16)
        resumed = call(j + "claim", {"lease_ms": 2500}, on=restored)
        assert resumed["id"] == 10 and resumed["checkpoint"] == 2 and resumed["token"] > claimed["token"]
        call(j + "finish", {"id": 10, "token": claimed["token"], "history": generation}, "stale_claim", on=restored)
        assert call(j + "finish", {"id": 10, "token": resumed["token"], "history": generation}, on=restored)["state"] == "done"
        call(j + "request_compensation", {"id": 10}, on=restored)
        compensating = call(j + "claim", {"lease_ms": 2500}, on=restored)
        assert compensating["state"] == "compensating_lease"
        assert call(j + "compensate", {"id": 10, "token": compensating["token"],
                                     "history": generation}, on=restored)["state"] == "compensated"
        call(j + "compensate", {"id": 10, "token": compensating["token"],
                               "history": generation}, "stale_claim", on=restored)
        # Source insertion order, not externally supplied IDs or due times,
        # fences this key: the later smaller ID cannot overtake its live head.
        call(q + "enqueue", dict(enqueue, id=31, key="order-key", payload=1), on=restored)
        call(q + "enqueue", dict(enqueue, id=30, key="order-key", payload=1), on=restored)
        head = call(q + "claim", {"lease_ms": 2500}, on=restored)
        assert head["id"] == 31
        assert call(q + "claim", {"lease_ms": 2500}, on=restored) is None
        call(q + "ack", {"id": 31, "token": head["token"], "history": generation}, on=restored)
        following = call(q + "claim", {"lease_ms": 2500}, on=restored)
        assert following["id"] == 30
        call(q + "ack", {"id": 30, "token": following["token"], "history": generation}, on=restored)
        with sqlite3.connect(restored) as connection:
            assert connection.execute("SELECT stock,reserved,completed FROM Orders WHERE id=1").fetchone() == (97, 3, 0)
            assert connection.execute("SELECT count(*) FROM ral_internal_inbox").fetchone() == (prior_inbox + 5,)
            assert connection.execute("SELECT count(*) FROM ral_internal_audit").fetchone()[0] == audit_before_history + 5
        # Compensation itself can lose its worker. Reclaiming its lease must
        # fence the late compensator and execute the reverse effect only once.
        call(j + "schedule", {"id": 42, "target_id": 1, "checkpoint": 1, "due_at_ms": due}, on=restored)
        ordinary = call(j + "claim", {"lease_ms": 2500}, on=restored)
        assert ordinary["id"] == 42
        call(j + "finish", {"id": 42, "token": ordinary["token"], "history": generation}, on=restored)
        call(j + "request_compensation", {"id": 42}, on=restored)
        call(j + "request_compensation", {"id": 42}, "invalid_state", on=restored)
        old_compensation = call(j + "claim", {"lease_ms": 60}, on=restored)
        assert old_compensation["id"] == 42
        time.sleep(0.11)
        new_compensation = call(j + "claim", {"lease_ms": 2500}, on=restored)
        assert new_compensation["id"] == 42 and new_compensation["token"] > old_compensation["token"]
        call(j + "compensate", {"id": 42, "token": old_compensation["token"],
                               "history": generation}, "stale_claim", on=restored)
        assert call(j + "compensate", {"id": 42, "token": new_compensation["token"],
                                     "history": generation}, on=restored)["state"] == "compensated"
        call(j + "compensate", {"id": 42, "token": new_compensation["token"],
                               "history": generation}, "stale_claim", on=restored)
        with sqlite3.connect(restored) as connection:
            assert connection.execute("SELECT stock,reserved,completed FROM Orders WHERE id=1").fetchone() == (98, 2, 0)
            assert connection.execute("SELECT count(*) FROM ral_internal_inbox").fetchone() == (prior_inbox + 7,)
            assert connection.execute("SELECT count(*) FROM ral_internal_audit").fetchone()[0] == audit_before_history + 7
        print("durable native recovery, fencing, retry ordering, checkpoints and compensation exercised")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: durable_smoke.py PATH_TO_COMPILED_APP")
    main(sys.argv[1])
