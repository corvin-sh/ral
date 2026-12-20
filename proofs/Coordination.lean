import Init

/-!
Abstract resource-side fencing model. `accept` is one atomic *resource* transition
corresponding to the SQLite guarded row update, NOT a proof of etcd's Lease or
of compiler/runtime refinement. Lease validation and transport history are
premises, not theorems. A previously validated lease may expire between a
linearizable etcd read and an independent SQLite commit; this model deliberately
does not claim that every such late commit is impossible.
-/
namespace Coordination

structure Resource where
  cluster : String
  epoch : String
  maxRevision : Nat
  value : Int
  deriving DecidableEq

def accept (s : Resource) (cluster epoch : String) (revision : Nat) (next : Int) : Resource :=
  if cluster = s.cluster ∧ epoch = s.epoch ∧ s.maxRevision ≤ revision then
    { s with maxRevision := revision, value := next }
  else s

theorem accepted_newer_rejects_older
    (s : Resource) (newer older : Nat) (first second : Int)
    (eligible : s.maxRevision ≤ newer) (older_lt : older < newer) :
    accept (accept s s.cluster s.epoch newer first) s.cluster s.epoch older second =
      accept s s.cluster s.epoch newer first := by
  have no_old : ¬ newer ≤ older := Nat.not_le.mpr older_lt
  simp [accept, eligible, no_old]

theorem wrong_cluster_keeps_resource
    (s : Resource) (other : String) (revision : Nat) (next : Int)
    (wrong : other ≠ s.cluster) :
    accept s other s.epoch revision next = s := by
  simp [accept, wrong]

theorem wrong_epoch_keeps_resource
    (s : Resource) (other : String) (revision : Nat) (next : Int)
    (wrong : other ≠ s.epoch) :
    accept s s.cluster other revision next = s := by
  simp [accept, wrong]

/- `Coordinator::owner` is the observedLive read; `BEGIN IMMEDIATE`,
   `guard`, `transition_row` and `COMMIT` are separate SQLite steps.
   `splitReadCommit` deliberately cannot observe lease validity at commit. -/
def splitReadCommit (observedLive : Bool) (s : Resource)
    (cluster epoch : String) (revision : Nat) (next : Int) : Resource :=
  if observedLive then accept s cluster epoch revision next else s

/- The etcd read observes true, expiry occurs while the holder is paused,
   and SQLite still commits its effect before any newer token is accepted. -/
example :
    splitReadCommit true ⟨"cluster", "epoch", 0, 0⟩
      "cluster" "epoch" 1 7 =
    ⟨"cluster", "epoch", 1, 7⟩ := by
  decide

end Coordination
