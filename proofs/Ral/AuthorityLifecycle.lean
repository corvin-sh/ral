import Ral.AuthorityLifecycleData
import Ral.Module
import Ral.AtomicPreparation

namespace Ral.AuthorityLifecycle
open DomainWorkLifecycle.Computation

/- Failure codes preserve source distinctions: 401 unauthorized, 403 forbidden,
   400 invalid input, 500 local state/arithmetic failure, 409 token collision.
   Byte syntax/digest authenticity is a protocol/crypto adapter premise. -/
def currentEpoch (s : C a stateTy) (subject tenant : C a S) : C a (Fallible S) :=
  let found := fold (state.epochs s) none
    (let r := fst identity; let outer := snd (snd identity)
     choose (both (sEqual (Epoch.subject r) (outer.compose subject))
       (sEqual (Epoch.tenant r) (outer.compose tenant))) (right r) (fst (snd identity)))
  branch found (success (scalar 0))
    (let r := fst identity
     choose (sEqual (Epoch.disabled r) (scalar 1)) (failure 401)
       (guard (sEqual (Epoch.disabled r) (scalar 0)) 500 (success (Epoch.epoch r))))

def issuerLive (s : C a stateTy) (issuer : C a (.option Bytes)) (includeSessions : Bool) : C a .boolean :=
  branch issuer (bool true)
    (let key := fst identity; let snapshot := (snd identity).compose s
     let live (rows : C _ (.list EntryTy)) := branch (findEntry key rows) (bool true)
       (sEqual (Entry.revoked (fst identity)) (scalar 0))
     both (live (state.credentials snapshot))
       (if includeSessions then live (state.sessions snapshot) else bool true))

def identityEntry (subject tenant role expires epoch : C a S)
    (bearer capability : C a (.option Bytes)) : C a EntryTy :=
  Entry.make (constant emptyBytes) subject tenant role expires epoch (scalar 0)
    (constant emptyBytes) (scalar 0) (constant emptyBytes) capability bearer

/-- Absent credential differs from a present revoked/expired credential; the
    latter must not fall through to a same-digest session. -/
def credential (s : C a stateTy) (digest : C a Bytes) (time : C a N) : C a (Fallible (.option EntryTy)) :=
  branch (findEntry digest (state.credentials s)) (success none)
    (let r := fst identity; let outer := snd identity
     guard (both (sEqual (Entry.revoked r) (scalar 0))
       (negate (sLe (Entry.expires r) (asSigned (outer.compose time))))) 401
       (require (currentEpoch (outer.compose s) (Entry.subject r) (Entry.tenant r))
         (let ep := fst identity; let row := fst (snd identity)
          success (right (identityEntry (Entry.subject row) (Entry.tenant row) (Entry.role row)
            (Entry.expires row) ep (right (Entry.digest row)) none)))))

abbrev WalkInput := Ty.product (.option Bytes) (.product EntryTy (.product stateTy N))
/-- Each link is looked up from the complete capability table. The current root
    counts against the 16-link bound; dangling parents and cycles fail closed. -/
def walk : Nat → C WalkInput (Fallible .unit)
  | 0 => guard (negate (isSome (fst identity))) 401 (success (constant .unit))
  | n + 1 => branch (fst identity) (success (constant .unit))
      (let key := fst identity; let x := snd identity
       let snapshot := fst (snd (snd x))
       require (demand (findEntry key (state.capabilities snapshot)) 500)
         (let r := fst identity; let original := snd (snd identity)
          let root := fst (snd original); let snapshot := fst (snd (snd original)); let time := snd (snd (snd original))
          guard (both (sameOwner r root)
            (both (sEqual (Entry.role r) (Entry.role root))
              (both (sEqual (Entry.epoch r) (Entry.epoch root))
                (both (sEqual (Entry.revoked r) (scalar 0))
                  (negate (sLe (Entry.expires r) (asSigned time))))))) 401
            (guard (issuerLive snapshot (Entry.issuer r) true) 401
              ((pair (Entry.parent r) (pair root (pair snapshot time))).compose (walk n)))))

abbrev DepthInput := Ty.product (.option Bytes) stateTy
def depth : Nat → C DepthInput .boolean
  | 0 => negate (isSome (fst identity))
  | n + 1 => branch (fst identity) (bool true)
      (let key := fst identity; let snapshot := snd (snd identity)
       branch (findEntry key (state.capabilities snapshot)) (bool false)
         ((pair (Entry.parent (fst identity)) (snd (snd (snd identity)))).compose (depth n)))

def principalExpiry (p : C a PrincipalTy) : C a S :=
  branch (Principal.expires p) (asSigned (number machineMax)) (fst identity)
def principalUnexpired (p : C a PrincipalTy) (time : C a N) : C a .boolean :=
  branch (Principal.expires p) (bool true)
    (negate (sLe (fst identity) (asSigned ((snd identity).compose time))))

abbrev AuthInput := Ty.product PrincipalTy (.product stateTy N)
def authenticate : C AuthInput (Fallible EntryTy) :=
  let p := fst identity; let s := fst (snd identity); let time := snd (snd identity)
  let kind := Principal.kind p
  let provisioned := require (currentEpoch s (Principal.subject p) (Principal.tenant p))
    (let ep := fst identity; let p := fst (snd identity)
     success (identityEntry (Principal.subject p) (Principal.tenant p) (Principal.role p)
       (principalExpiry p) ep (right (Principal.digest p)) none))
  let session := require (credential s (Principal.digest p) time)
    (branch (fst identity)
      (let original := snd (snd identity); let p := fst original; let s := fst (snd original); let time := snd (snd original)
       require (demand (findEntry (Principal.digest p) (state.sessions s)) 401)
         (let r := fst identity; let original := snd (snd (snd identity))
          let s := fst (snd original); let time := snd (snd original)
          guard (both (sEqual (Entry.revoked r) (scalar 0))
            (negate (sLe (Entry.expires r) (asSigned time)))) 401
            (require (currentEpoch s (Entry.subject r) (Entry.tenant r))
              (let ep := fst identity; let r := fst (snd identity)
               let original := snd (snd (snd (snd identity))); let s := fst (snd original)
               guard (both (sEqual (Entry.epoch r) ep) (issuerLive s (Entry.issuer r) false)) 401
                 (success (identityEntry (Entry.subject r) (Entry.tenant r) (Entry.role r)
                   (Entry.expires r) (Entry.epoch r) (right (Entry.digest r)) none))))))
      (success (fst identity)))
  let capability := require (demand (findEntry (Principal.digest p) (state.capabilities s)) 401)
    (let r := fst identity; let original := snd identity; let s := fst (snd original); let time := snd (snd original)
     guard (both (sEqual (Entry.revoked r) (scalar 0))
       (negate (sLe (Entry.expires r) (asSigned time)))) 401
       (require (currentEpoch s (Entry.subject r) (Entry.tenant r))
         (let ep := fst identity; let r := fst (snd identity); let original := snd (snd identity)
          let s := fst (snd original); let time := snd (snd original)
          guard (sEqual (Entry.epoch r) ep) 401
            (require ((pair (right (Entry.digest r)) (pair r (pair s time))).compose (walk 16))
              (let r := (snd identity).compose r
               success (identityEntry (Entry.subject r) (Entry.tenant r) (Entry.role r)
                 (Entry.expires r) (Entry.epoch r) none (right (Entry.digest r))))))))
  choose (smallEqual kind (small 1))
    (require (currentEpoch s (Principal.subject p) (scalar 0))
      (success (identityEntry (Principal.subject (fst (snd identity))) (scalar 0) (scalar 0)
        (asSigned (number machineMax)) (fst identity) none none)))
    (choose (smallEqual kind (small 2))
      (guard (both (principalUnexpired p time)
        (issuerLive s (right (Principal.digest p)) false)) 401 provisioned)
      (choose (smallEqual kind (small 3)) session
        (choose (smallEqual kind (small 4)) capability (failure 401))))

def auth (p : C a PrincipalTy) (s : C a stateTy) (time : C a N) : C a (Fallible EntryTy) :=
  (pair p (pair s time)).compose authenticate

def scope (s : C a stateTy) (who : C a EntryTy) (resource : C a Bytes)
    (rowId : C a S) (action : C a Bytes) : C a .boolean :=
  branch (Entry.parent who) (bool true)
    (let key := fst identity; let outer := snd identity
     branch (findEntry key (state.capabilities (outer.compose s))) (bool false)
       (let r := fst identity; let original := snd (snd identity)
        both (equalBytes (Entry.resource r) (original.compose resource))
          (both (sEqual (Entry.rowId r) (original.compose rowId))
            (either (equalBytes (Entry.action r) (original.compose action))
              (both (equalBytes (Entry.action r) (constant (bytes "write")))
                (equalBytes (original.compose action) (constant (bytes "read"))))))))

def optionalMatch (expected : C a (.option S)) (actual : C a S) : C a .boolean :=
  branch expected (bool true) (sEqual (fst identity) ((snd identity).compose actual))

/-- The attribute index is a source field index. Missing fields fail rather than
    supplying a caller-selected policy result. -/
def attributeMatch (attributeTest : C a (.option (.product .nat S)))
    (values : C a (.list (.product .nat S))) : C a .boolean :=
  branch attributeTest (bool true)
    (let attr := fst identity; let outer := snd identity
     fold (outer.compose values) (bool false)
       (let field := fst identity; let context := snd (snd identity)
        either (both (smallEqual (fst field) (fst (context.compose attr)))
          (sEqual (snd field) (snd (context.compose attr)))) (fst (snd identity))))

/-- Role/action/attribute derivation from the complete fixed policy descriptor. -/
def policyAllowed (d : C a DescriptorTy) (who : C a EntryTy) (action : C a Bytes) : C a .boolean :=
  let policies := Descriptor.policies d
  let any := fold policies (bool false)
    (let p := fst identity; let outer := snd (snd identity)
     either (both (sEqual (Policy.role p) (Entry.role (outer.compose who)))
       (both (equalBytes (Policy.action p) (outer.compose action))
         (attributeMatch (Policy.attributeTest p) (Descriptor.values (outer.compose d))))) (fst (snd identity)))
  either (negate (isSome (fold policies none (right (fst identity))))) any

def isProtected (d : C a DescriptorTy) : C a .boolean :=
  either (isSome (Descriptor.owner d)) (either (isSome (Descriptor.tenant d))
    (isSome (fold (Descriptor.policies d) none (right (fst identity)))))

def rowAllowed (s : C a stateTy) (who : C a EntryTy) (d : C a DescriptorTy)
    (rowId : C a S) (action : C a Bytes) : C a .boolean :=
  both (isProtected d) (both (optionalMatch (Descriptor.owner d) (Entry.subject who))
    (both (optionalMatch (Descriptor.tenant d) (Entry.tenant who))
      (both (policyAllowed d who action) (scope s who (Descriptor.resource d) rowId action))))

def namedAllowed (s : C a stateTy) (who : C a EntryTy) (d : C a DescriptorTy)
    (action : C a Bytes) : C a .boolean :=
  both (fold (Descriptor.roles d) (bool false)
    (either (sEqual (fst identity) (Entry.role ((snd (snd identity)).compose who))) (fst (snd identity))))
    (scope s who (Descriptor.resource d) (scalar 0) action)

abbrev Prepared := Ty.product stateTy (.option EntryTy)
def inputState (x : C a Input) := fst x
def request (x : C a Input) := snd x
def authenticated (x : C a Input) := auth (Request.principal (request x)) (inputState x) (Request.authTime (request x))

def newEntry (who : C a EntryTy) (q : C a RequestTy) (expiry : C a S)
    (capability named challenge credential : Bool) : C a EntryTy :=
  Entry.make (Request.fresh q) (Entry.subject who) (Entry.tenant who)
    (if challenge then scalar 0 else Entry.role who)
    expiry (if credential then scalar 0 else Entry.epoch who) (scalar 0)
    (if capability then Descriptor.resource (Request.descriptor q) else constant emptyBytes)
    (if capability && !named then Request.rowId q else scalar 0)
    (if capability then Request.action q else constant emptyBytes)
    (if capability then Entry.parent who else none)
    (if challenge || credential then none else Entry.issuer who)

def minimum (a b : C x S) : C x S := choose (sLe a b) a b
def expiry (who : C a EntryTy) (q : C a RequestTy) (duration : C a N) : C a (Fallible S) :=
  bind (add (Request.expiryTime q) duration)
    (guard (le (fst identity) (number machineMax)) 500
      (success (minimum (asSigned (fst identity)) (Entry.expires ((snd identity).compose who)))))

def fresh (digest : C a Bytes) (rows : C a (.list EntryTy)) : C a .boolean :=
  negate (isSome (findEntry digest rows))
def completed (s : C a stateTy) (out : C a (.option EntryTy) := none) : C a (Fallible Prepared) :=
  success (pair s out)
def nonCapability (p : C a PrincipalTy) : C a .boolean := negate (smallEqual (Principal.kind p) (small 4))

inductive Operation where
  | authorize | authorizeRow | authorizeNamed | createSession | endSession | revokeAll
  | challenge | consumeChallenge | delegateRow | delegateNamed | revokeCapability | rotateCredential
  deriving DecidableEq, Repr

def createAfterAuth (op : Operation) : C (.product EntryTy Input) (Fallible Prepared) :=
  let who := fst identity; let x := snd identity; let q := request x
  let duration := if op = .createSession then number 3600 else if op = .challenge then number 300
    else if op = .rotateCredential then number 86400 else Request.seconds q
  require (expiry who q duration)
    (let exp := fst identity; let ctx := snd identity; let who := fst ctx; let x := snd ctx
     let s := inputState x; let q := request x
     let r := newEntry who q exp (op = .delegateRow || op = .delegateNamed)
       (op = .delegateNamed) (op = .challenge) false
     let next := if op = .createSession then
         state.make (state.epochs s) (cons r (state.sessions s)) (state.challenges s) (state.capabilities s) (state.credentials s)
       else if op = .challenge then
         state.make (state.epochs s) (state.sessions s) (cons r (state.challenges s)) (state.capabilities s) (state.credentials s)
       else
         state.make (state.epochs s) (state.sessions s) (state.challenges s) (cons r (state.capabilities s)) (state.credentials s)
     let rows := if op = .createSession then state.sessions s else if op = .challenge then state.challenges s else state.capabilities s
     let final := guard (fresh (Request.fresh q) rows) 409 (completed next (right r))
     let bounded := if op = .delegateRow then
         guard ((pair (Entry.parent who) s).compose (depth 15)) 403 final else final
     if op = .createSession then
       guard (negate (sLe exp (asSigned (Request.finalTime q)))) 401 bounded
     else bounded)

def replaceEpoch (s : C a stateTy) (who : C a EntryTy) : C a stateTy :=
  let matchesOwner (r : C _ EpochTy) (w : C _ EntryTy) :=
    both (sEqual (Epoch.subject r) (Entry.subject w)) (sEqual (Epoch.tenant r) (Entry.tenant w))
  let updated := fold (state.epochs s) (pair (bool false) empty)
    (let r := fst identity; let acc := fst (snd identity); let outer := snd (snd identity)
     let w := outer.compose who
     let hit := matchesOwner r w
     pair (either hit (fst acc))
       (cons (choose hit (Epoch.make (Epoch.subject r) (Epoch.tenant r)
         (sAdd (Entry.epoch w) (scalar 1)) (Epoch.disabled r)) r) (snd acc)))
  bind updated
    (let result := fst identity; let outer := snd identity
     let w := outer.compose who; let snapshot := outer.compose s
     state.make (choose (fst result) (snd result)
       (cons (Epoch.make (Entry.subject w) (Entry.tenant w) (sAdd (Entry.epoch w) (scalar 1)) (scalar 0)) (snd result)))
       (state.sessions snapshot) (state.challenges snapshot) (state.capabilities snapshot) (state.credentials snapshot))

def rotateAfterAuth : C (.product EntryTy Input) (Fallible Prepared) :=
  let who := fst identity; let x := snd identity; let q := request x
  require (expiry who q (number 86400))
    (let exp := fst identity; let ctx := snd identity; let who := fst ctx; let x := snd ctx
     let s := inputState x; let q := request x; let issuer := Principal.digest (Request.principal q)
     let new := newEntry who q exp false false false true
     let issuerRow := Entry.make issuer (Entry.subject who) (Entry.tenant who) (Entry.role who)
       (Entry.expires who) (scalar 0) (scalar 1) (constant emptyBytes) (scalar 0) (constant emptyBytes) none none
     let old := findEntry issuer (state.credentials s)
     let revoked := branch old
       (cons ((snd identity).compose issuerRow) (state.credentials ((snd identity).compose s)))
       (replaceEntry (withRevoked (fst identity)) (state.credentials ((snd identity).compose s)))
     guard (both (fresh (Request.fresh q) (state.credentials s)) (negate (equalBytes (Request.fresh q) issuer))) 409
       (completed (state.make (state.epochs s) (state.sessions s) (state.challenges s)
         (state.capabilities s) (cons new revoked)) (right new)))

def afterAuth (op : Operation) : C (.product EntryTy Input) (Fallible Prepared) :=
  let who := fst identity; let x := snd identity; let s := inputState x; let q := request x
  match op with
  | .authorize => completed s (right who)
  | .authorizeRow => guard (rowAllowed s who (Request.descriptor q) (Request.rowId q) (Request.action q)) 403 (completed s (right who))
  | .authorizeNamed => guard (namedAllowed s who (Request.descriptor q) (Request.action q)) 403 (completed s (right who))
  | .createSession | .challenge => createAfterAuth op
  | .rotateCredential => rotateAfterAuth
  | .endSession =>
      require (demand (findEntry (Principal.digest (Request.principal q)) (state.sessions s)) 403)
        (let r := fst identity; let s := inputState (snd (snd identity))
         completed (state.make (state.epochs s) (replaceEntry (withRevoked r) (state.sessions s))
           (state.challenges s) (state.capabilities s) (state.credentials s)))
  | .revokeAll =>
      guard (sLe (Entry.epoch who) (asSigned (number (machineMax - 1)))) 500
        (completed (replaceEpoch s who))
  | .consumeChallenge =>
      require (demand (findEntry (Request.target q) (state.challenges s)) 403)
        (let r := fst identity; let ctx := snd identity; let who := fst ctx; let x := snd ctx
         let s := inputState x; let q := request x
         guard (both (sameOwner r who) (both (sEqual (Entry.epoch r) (Entry.epoch who))
           (negate (sLe (Entry.expires r) (asSigned (Request.finalTime q)))))) 403
           (let remaining := fold (state.challenges s) empty
              (let head := fst identity; let outer := snd (snd identity)
               choose (equalBytes (Entry.digest head) (Request.target (outer.compose q)))
                 (fst (snd identity)) (cons head (fst (snd identity))))
            completed (state.make (state.epochs s) (state.sessions s) remaining (state.capabilities s) (state.credentials s))))
  | .revokeCapability =>
      require (demand (findEntry (Request.target q) (state.capabilities s)) 403)
        (let r := fst identity; let ctx := snd identity; let who := fst ctx; let x := snd ctx; let s := inputState x
         let direct := branch (Entry.parent who) (bool true)
           (let key := fst identity; let row := (snd identity).compose r
            either (equalBytes (Entry.digest row) key)
              (branch (Entry.parent row) (bool false) (equalBytes (fst identity) (fst (snd identity)))))
         guard (both (sameOwner r who) direct) 403
           (completed (state.make (state.epochs s) (state.sessions s) (state.challenges s)
             (replaceEntry (withRevoked r) (state.capabilities s)) (state.credentials s))))
  | .delegateNamed =>
      guard (namedAllowed s who (Request.descriptor q) (Request.action q)) 403
        (guard ((pair (Entry.parent who) s).compose (depth 15)) 403
          (createAfterAuth op))
  | .delegateRow =>
      guard (both (sLe (scalar 0) (Request.rowId q))
        (both (isSome (fold (Descriptor.resource (Request.descriptor q)) none (right (fst identity))))
          (both (either (equalBytes (Request.action q) (constant (bytes "read")))
            (equalBytes (Request.action q) (constant (bytes "write"))))
            (both (le (number 1) (Request.seconds q)) (le (Request.seconds q) (number 3600)))))) 400
        (guard (isProtected (Request.descriptor q)) 403
          (require (auth (Request.principal q) s (Request.accessTime q))
            (let live := fst identity; let ctx := snd identity; let x := snd ctx; let s := inputState x; let q := request x
             guard (rowAllowed s live (Request.descriptor q) (Request.rowId q) (Request.action q)) 403
               (ctx.compose (createAfterAuth op)))))

/-- Distinct credential precheck, authentication, expiry-base, second row-auth,
    and final session expiry observations are not silently identified. -/
def prepare (op : Operation) : C Input (Fallible Prepared) :=
  let x : C Input Input := identity; let s := inputState x; let q := request x; let p := Request.principal q
  let execute := require (authenticated x) (afterAuth op)
  let credentialPrecheck := require (credential s (Principal.digest p) (Request.preTime q))
    (guard (isSome (fst identity)) 403 ((snd identity).compose execute))
  match op with
  | .authorizeRow => guard (isProtected (Request.descriptor q)) 403 execute
  | .createSession => guard (nonCapability p) 403
      (choose (smallEqual (Principal.kind p) (small 3)) credentialPrecheck execute)
  | .rotateCredential => choose (smallEqual (Principal.kind p) (small 2)) execute
      (choose (smallEqual (Principal.kind p) (small 3)) credentialPrecheck (failure 403))
  | .endSession => guard (smallEqual (Principal.kind p) (small 3)) 403 execute
  | .revokeAll | .challenge | .consumeChallenge => guard (nonCapability p) 403 execute
  | .delegateNamed => guard (both (le (number 1) (Request.seconds q))
      (le (Request.seconds q) (number 3600))) 403 execute
  | _ => execute

def transition (op : Operation) : C Input Result :=
  branch (prepare op)
    (pair (fst identity) (pair (inputState (snd identity)) none))
    (pair (small 0) (fst identity))

/-- Every failed preparation returns the entire original state. -/
theorem failure_rollback (op : Operation) (x : Checked Input) (code : Checked .nat)
    (h : (prepare op).model x = .left code) :
    (transition op).code.meaning x = .pair code (.pair x.parts.1 (.left .unit)) := by
  rw [(transition op).correct]
  simp only [transition, branch, branchModel, h, Checked.branch, Checked.left, pair, first,
    second, compose, inputState, fst, snd, identity, id_eq, none, constant,
    Checked.parts_pair]

def advanceEpoch (r : C a EpochTy) : C a EpochTy :=
  Epoch.make (Epoch.subject r) (Epoch.tenant r)
    (asSigned (add (snd (Epoch.epoch r)) (number 1))) (Epoch.disabled r)

/-- The restore update retains subject, tenant and disabled status and advances
    the binary magnitude by exactly one. Admission below separately rejects
    negative or exhausted generations before any successor is published. -/
theorem advanceEpoch_spec (r : Checked EpochTy) :
    (advanceEpoch identity).code.meaning r =
      .pair r.parts.1 (.pair r.parts.2.parts.1
        (.pair (.pair (Library.boolean false)
          (Library.BinaryNatural.encode
            (Library.BinaryNatural.value r.parts.2.parts.2.parts.1.parts.2 + 1)))
          r.parts.2.parts.2.parts.2)) := by
  rw [(advanceEpoch identity).correct]
  simp only [advanceEpoch, Epoch.make, Epoch.subject, Epoch.tenant, Epoch.epoch,
    Epoch.disabled, asSigned, add, pair, compose, fst, snd, first, second, identity,
    id_eq, number, constant, binary, Checked.parts_pair,
    Library.BinaryNatural.value_encode]
  rfl

def epochCanAdvance (r : C a EpochTy) : C a .boolean :=
  both (negate (fst (Epoch.epoch r)))
    (le (add (snd (Epoch.epoch r)) (number 1)) (number machineMax))
def advanceEpochs : C (.list EpochTy) (.option (.list EpochTy)) :=
  fold identity (right empty)
    (branch (fst (snd identity)) none
      (let acc := fst identity; let row := fst (snd identity)
       choose (epochCanAdvance row) (right (cons (advanceEpoch row) acc)) none))

def invalidation : C stateTy (.option stateTy) :=
  branch ((state.epochs identity).compose advanceEpochs) none
    (right (state.make (fst identity) empty empty empty empty))

def invalidateModel (x : Checked stateTy) : Option (Checked stateTy) :=
  match (advanceEpochs.model (epochs x)).branch with
  | .inl _ => Option.none
  | .inr bumped => some (.pair bumped (.pair (Library.sequence []) (.pair (Library.sequence [])
      (.pair (Library.sequence []) (Library.sequence [])))))

def invalidateAfterRestore : PureFunction stateTy (.option stateTy) := invalidation.code
theorem invalidateAfterRestore_spec (x : Checked stateTy) :
    invalidateAfterRestore.meaning x = Library.optional (invalidateModel x) := by
  rw [show invalidateAfterRestore = invalidation.code from rfl, invalidation.correct]
  cases h : (advanceEpochs.model x.parts.1).branch <;>
    simp only [invalidation, branch, branchModel, compose, state.epochs, fst, first,
      identity, id_eq, epochs, h, invalidateModel, none, constant, right, state.make,
      pair, empty, Library.optional] <;> rfl

theorem invalidated_state (x next : Checked stateTy) (h : invalidateModel x = some next) :
    sessions next = Library.sequence [] ∧ challenges next = Library.sequence [] ∧
    capabilities next = Library.sequence [] ∧ credentials next = Library.sequence [] := by
  unfold invalidateModel at h
  cases e : (advanceEpochs.model (epochs x)).branch <;> simp only [e] at h
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

/- Static operator Scoped claims are external configuration. Clearing a stored
   credential tombstone can make such a claim acceptable again (security.rs
   90–94). The rejection law below intentionally covers Session/Capability only. -/

/-- Session and capability principal constructors carry no trusted scalar claims. -/
def bearerPrincipal (kind : Nat) (digest : Checked Bytes) : Checked PrincipalTy :=
  .pair (.nat kind) (.pair digest (.pair (Library.Scalar.integer 0)
    (.pair (Library.Scalar.integer 0) (.pair (Library.Scalar.integer 0) (.left .unit)))))

theorem invalidated_authentication_rejected (x next : Checked stateTy)
    (h : invalidateModel x = some next) (digest : Checked Bytes) (time : Checked N) :
    authenticate.code.meaning (.pair (bearerPrincipal 3 digest) (.pair next time)) = .left (.nat 401) ∧
    authenticate.code.meaning (.pair (bearerPrincipal 4 digest) (.pair next time)) = .left (.nat 401) := by
  unfold invalidateModel at h
  cases e : (advanceEpochs.model (epochs x)).branch <;> simp only [e] at h
  · cases h
  · cases h
    constructor <;> rw [authenticate.correct] <;> rfl

abbrev Interface := Operation → PureFunction Input Result
def definition : Module.Definition Interface :=
  ⟨⟨"domain.authority.lifecycle", 1⟩, fun op => (transition op).code⟩
def specification : Module.Specification Interface :=
  ⟨definition.identity, fun implementation => ∀ op x,
    (implementation op).meaning x = (transition op).model x⟩
theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ op => (transition op).correct⟩
def client : Interface := (Module.importDefinition definition specification certificate True.intro).val
theorem client_spec (op : Operation) (x : Checked Input) :
    (client op).meaning x = (transition op).model x :=
  Module.import_sound definition specification certificate True.intro op x
theorem authenticate_spec (x : Checked AuthInput) :
    authenticate.code.meaning x = authenticate.model x := authenticate.correct x
theorem bounded_ancestry_spec (bound : Nat) (x : Checked WalkInput) :
    (walk bound).code.meaning x = (walk bound).model x := (walk bound).correct x
theorem current_epoch_spec (s : Checked stateTy) (subject tenant : Checked S) :
    (currentEpoch (constant s) (constant subject) (constant tenant) : C .unit (Fallible S)).code.meaning .unit =
      (currentEpoch (constant s) (constant subject) (constant tenant) : C .unit (Fallible S)).model .unit :=
  DomainWorkLifecycle.Computation.correct _ _

/-- Existing DomainAuthority clients consume a decision computed from complete
    live lookups and policy descriptors, never a request-supplied allow flag.
    Owner/tenant/ancestry were checked on binary scalars and complete digests. -/
def factsOfDecision : C .boolean DomainAuthority.Facts :=
  let same := pair (small 0) (small 0)
  let row := pair (pair same same) (pair (bool true) (bool true))
  pair identity (pair row (pair empty empty))

theorem factsOfDecision_sound (b : Bool) :
    DomainAuthority.authority.meaning (factsOfDecision.model (Library.boolean b)) =
      Library.boolean b := by
  cases b <;> rfl

def deriveFacts : C Input DomainAuthority.Facts :=
  (branch (prepare .authorizeRow) (bool false) (bool true)).compose factsOfDecision
def deriveAuthority : C Input .boolean := deriveFacts.compose authority

abbrev DisclosureInput := Ty.product Input (.product Bytes Bytes)
def discloseAfterHistory : C DisclosureInput (Fallible (.option EntryTy)) :=
  require ((fst identity).compose (prepare .authorizeRow))
    (let prepared := fst identity; let histories := snd (snd identity)
     guard (equalBytes (fst histories) (snd histories)) 409 (success (snd prepared)))

theorem current_authority_before_history (x : Checked Input) (old current : Checked Bytes)
    (error : Checked .nat) (denied : (prepare .authorizeRow).model x = .left error) :
    discloseAfterHistory.code.meaning (.pair x (.pair old current)) = .left error := by
  rw [discloseAfterHistory.correct]
  simp only [discloseAfterHistory, require, branch, branchModel, compose, fst, first,
    identity, id_eq, Checked.parts_pair, denied, Checked.branch, Checked.left, left]

theorem deriveFacts_spec (x : Checked Input) :
    deriveFacts.code.meaning x = deriveFacts.model x := deriveFacts.correct x
theorem disclosure_spec (x : Checked DisclosureInput) :
    discloseAfterHistory.code.meaning x = discloseAfterHistory.model x := discloseAfterHistory.correct x

/-- State-and-effects publication consumes the computed complete successor. The permission
    argument is a proof about this exact compiled code, not a runtime grant or
    an authorization bit. Host SQL durability remains an adapter assumption. -/
abbrev Reply := Ty.product .nat (.option EntryTy)
def publicationPacket (op : Operation) : C Input (.product stateTy Reply) :=
  bind (transition op)
    (let result := fst identity
     pair (fst (snd result)) (pair (fst result) (snd (snd result))))
def publication (op : Operation)
    (pureCode : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (publicationPacket op).code.code) = true) :
    Term [stateTy, RequestTy] event [] Reply :=
  AtomicPreparation.code (publicationPacket op).code pureCode

theorem publication_executes (op : Operation)
    (pureCode : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (publicationPacket op).code.code) = true)
    (world : World [stateTy, RequestTy] event) (extraSteps extraCells : Nat) :
    evaluate ((publicationPacket op).code.steps (AtomicPreparation.input world) + 19 + extraSteps)
      ((publicationPacket op).code.cells (AtomicPreparation.input world) + 14 + extraCells)
      (publication op pureCode) Environment.empty world =
      .success ((publicationPacket op).code.meaning (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world ((publicationPacket op).code.meaning
          (AtomicPreparation.input world)).parts.1) extraSteps extraCells :=
  AtomicPreparation.executes (publicationPacket op).code pureCode world extraSteps extraCells

theorem publication_before_put (op : Operation)
    (pureCode : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (publicationPacket op).code.code) = true)
    (world : World [stateTy, RequestTy] event) :
    evaluate ((publicationPacket op).code.steps (AtomicPreparation.input world) + 14)
      ((publicationPacket op).code.cells (AtomicPreparation.input world) + 14)
      (publication op pureCode) Environment.empty world = .resource .steps world 0 4 :=
  AtomicPreparation.before_put_exhaustion (publicationPacket op).code pureCode world

end Ral.AuthorityLifecycle
