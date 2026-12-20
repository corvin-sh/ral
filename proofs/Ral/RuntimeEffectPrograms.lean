import Ral.Native

namespace Ral.RuntimeEffectPrograms

/-- Logical slots, not host pointers. Slot zero and the unmodified Nat are frame witnesses. -/
def store : List Ty := [.product .nat .nat, .nat, .nat]

def address : Var store .nat := .successor .zero
def otherAddress : Var store .nat := .successor (.successor .zero)
def packedAddress : Var store (.product .nat .nat) := .zero

def increment (slot : Var store .nat) : Term store .nat context .unit :=
  .put slot (.successor (.get slot))

def publish : Term store .nat context .unit := .emit (.get address)

def failureCode : Nat := 2 ^ 192 + 77

/-- A write, an acknowledged publication, then a normal result. -/
def success : Term store .nat [] .nat :=
  .bind (increment address) (.bind publish (.get address))

/-- Explicit P0 failure retains the write/publication; only an outer policy may restore memory. -/
def failure : Term store .nat [] .nat :=
  .bind (increment address) (.bind publish (.fail failureCode))

/-- The second publication can fail after the first was acknowledged. -/
def twice : Term store .nat [] .nat :=
  .bind (increment address) (.bind publish
    (.bind (increment address) (.bind publish (.get address))))

/-- A borrowed reader cannot write its slot; the other owner slot may still change. -/
def borrowed : Term store .nat [] .nat :=
  .bind (increment otherAddress) (.get address)

def readonly : Term store .nat [] .nat := .get address

/-- Prepare both fields before a single admitted store update. -/
def packed : Term store .nat [] .nat :=
  .bind (.put packedAddress
    (.pair (.successor (.first (.get packedAddress)))
           (.successor (.second (.get packedAddress)))))
    (.first (.get packedAddress))

/-- Closed acceptance clients. This selector is not a restricted compiler profile. -/
def select : String → Option (Term store .nat [] .nat)
  | "success" => some success
  | "failure" => some failure
  | "twice" => some twice
  | "borrowed" => some borrowed
  | "readonly" => some readonly
  | "packed" => some packed
  | _ => none

/-- All these clients use the actual verified compiler, without a client-specific lowering. -/
theorem native_execution (term : Term store .nat [] .nat)
    (world : World store .nat) (steps cells : Nat) :
    Native.evaluate steps cells (Native.compile term) [] (Native.eraseWorld world) =
      Native.eraseOutcome (evaluate steps cells term Environment.empty world) :=
  Native.evaluate_preservation steps cells term Environment.empty world

end Ral.RuntimeEffectPrograms
