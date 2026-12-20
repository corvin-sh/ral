import Ral.WorkLifecycleData
import Ral.DomainScalar

namespace Ral.AuthorityLifecycle

/- Complete transaction snapshots. Digests and names are complete byte sequences,
   never reduced hashes. S is the existing signed binary representation; source
   integer columns are canonical signed-i64 values. A snapshot contains every
   row and has unique table keys. Descriptor inputs are compiler-bound source
   declarations and current row values, NOT caller-provided authorization bits.
   The adapter authenticates scoped claims, digest/token correspondence, clock
   observations, and transaction isolation/rollback. RNG success/freshness and
   SQL durability are not local theorems. -/
abbrev N := Library.BinaryNatural.type
abbrev S := Library.Scalar.signedType
abbrev Bytes := Ty.list .nat
abbrev C := DomainWorkLifecycle.Computation
open DomainWorkLifecycle.Computation

def fst (x : C a (.product b c)) : C a b := x.compose first
def snd (x : C a (.product b c)) : C a c := x.compose second

abbrev EpochTy : Ty := (.product S (.product S (.product S S)))
namespace Epoch
def subject (x : C a EpochTy) : C a S := x.compose (fst identity)
def tenant (x : C a EpochTy) : C a S := x.compose (fst (snd identity))
def epoch (x : C a EpochTy) : C a S := x.compose (fst (snd (snd identity)))
def disabled (x : C a EpochTy) : C a S := x.compose (snd (snd (snd identity)))
def make (subject : C a S) (tenant : C a S) (epoch : C a S) (disabled : C a S) : C a EpochTy := (pair subject (pair tenant (pair epoch disabled)))
end Epoch

/-- Shared, lossless SQL-row envelope. Every physical column is retained.
    Unused columns have canonical zero/empty/none values: challenges omit role,
    revoked, scope, parent and issuer; credentials omit epoch, scope, parent and
    issuer; sessions omit scope and parent. The Identity result uses issuer for
    the current bearer and parent for the current capability, as explicitly
    constructed by identityEntry. Times are distinct successful now() results. -/
abbrev EntryTy : Ty := (.product Bytes (.product S (.product S (.product S (.product S (.product S (.product S (.product Bytes (.product S (.product Bytes (.product (.option Bytes) (.option Bytes))))))))))))
namespace Entry
def digest (x : C a EntryTy) : C a Bytes := x.compose (fst identity)
def subject (x : C a EntryTy) : C a S := x.compose (fst (snd identity))
def tenant (x : C a EntryTy) : C a S := x.compose (fst (snd (snd identity)))
def role (x : C a EntryTy) : C a S := x.compose (fst (snd (snd (snd identity))))
def expires (x : C a EntryTy) : C a S := x.compose (fst (snd (snd (snd (snd identity)))))
def epoch (x : C a EntryTy) : C a S := x.compose (fst (snd (snd (snd (snd (snd identity))))))
def revoked (x : C a EntryTy) : C a S := x.compose (fst (snd (snd (snd (snd (snd (snd identity)))))))
def resource (x : C a EntryTy) : C a Bytes := x.compose (fst (snd (snd (snd (snd (snd (snd (snd identity))))))))
def rowId (x : C a EntryTy) : C a S := x.compose (fst (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))
def action (x : C a EntryTy) : C a Bytes := x.compose (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))
def parent (x : C a EntryTy) : C a (.option Bytes) := x.compose (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))
def issuer (x : C a EntryTy) : C a (.option Bytes) := x.compose (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))
def make (digest : C a Bytes) (subject : C a S) (tenant : C a S) (role : C a S) (expires : C a S) (epoch : C a S) (revoked : C a S) (resource : C a Bytes) (rowId : C a S) (action : C a Bytes) (parent : C a (.option Bytes)) (issuer : C a (.option Bytes)) : C a EntryTy := (pair digest (pair subject (pair tenant (pair role (pair expires (pair epoch (pair revoked (pair resource (pair rowId (pair action (pair parent issuer)))))))))))
end Entry

abbrev PrincipalTy : Ty := (.product .nat (.product Bytes (.product S (.product S (.product S (.option S))))))
namespace Principal
def kind (x : C a PrincipalTy) : C a .nat := x.compose (fst identity)
def digest (x : C a PrincipalTy) : C a Bytes := x.compose (fst (snd identity))
def subject (x : C a PrincipalTy) : C a S := x.compose (fst (snd (snd identity)))
def tenant (x : C a PrincipalTy) : C a S := x.compose (fst (snd (snd (snd identity))))
def role (x : C a PrincipalTy) : C a S := x.compose (fst (snd (snd (snd (snd identity)))))
def expires (x : C a PrincipalTy) : C a (.option S) := x.compose (snd (snd (snd (snd (snd identity)))))
def make (kind : C a .nat) (digest : C a Bytes) (subject : C a S) (tenant : C a S) (role : C a S) (expires : C a (.option S)) : C a PrincipalTy := (pair kind (pair digest (pair subject (pair tenant (pair role expires)))))
end Principal

abbrev PolicyTy : Ty := (.product S (.product Bytes (.option (.product .nat S))))
namespace Policy
def role (x : C a PolicyTy) : C a S := x.compose (fst identity)
def action (x : C a PolicyTy) : C a Bytes := x.compose (fst (snd identity))
def attributeTest (x : C a PolicyTy) : C a (.option (.product .nat S)) := x.compose (snd (snd identity))
def make (role : C a S) (action : C a Bytes) (attributeTest : C a (.option (.product .nat S))) : C a PolicyTy := (pair role (pair action attributeTest))
end Policy

abbrev DescriptorTy : Ty := (.product Bytes (.product (.option S) (.product (.option S) (.product (.list PolicyTy) (.product (.list S) (.list (.product .nat S)))))))
namespace Descriptor
def resource (x : C a DescriptorTy) : C a Bytes := x.compose (fst identity)
def owner (x : C a DescriptorTy) : C a (.option S) := x.compose (fst (snd identity))
def tenant (x : C a DescriptorTy) : C a (.option S) := x.compose (fst (snd (snd identity)))
def policies (x : C a DescriptorTy) : C a (.list PolicyTy) := x.compose (fst (snd (snd (snd identity))))
def roles (x : C a DescriptorTy) : C a (.list S) := x.compose (fst (snd (snd (snd (snd identity)))))
def values (x : C a DescriptorTy) : C a (.list (.product .nat S)) := x.compose (snd (snd (snd (snd (snd identity)))))
def make (resource : C a Bytes) (owner : C a (.option S)) (tenant : C a (.option S)) (policies : C a (.list PolicyTy)) (roles : C a (.list S)) (values : C a (.list (.product .nat S))) : C a DescriptorTy := (pair resource (pair owner (pair tenant (pair policies (pair roles values)))))
end Descriptor

abbrev stateTy : Ty := (.product (.list EpochTy) (.product (.list EntryTy) (.product (.list EntryTy) (.product (.list EntryTy) (.list EntryTy)))))
namespace state
def epochs (x : C a stateTy) : C a (.list EpochTy) := x.compose (fst identity)
def sessions (x : C a stateTy) : C a (.list EntryTy) := x.compose (fst (snd identity))
def challenges (x : C a stateTy) : C a (.list EntryTy) := x.compose (fst (snd (snd identity)))
def capabilities (x : C a stateTy) : C a (.list EntryTy) := x.compose (fst (snd (snd (snd identity))))
def credentials (x : C a stateTy) : C a (.list EntryTy) := x.compose (snd (snd (snd (snd identity))))
def make (epochs : C a (.list EpochTy)) (sessions : C a (.list EntryTy)) (challenges : C a (.list EntryTy)) (capabilities : C a (.list EntryTy)) (credentials : C a (.list EntryTy)) : C a stateTy := (pair epochs (pair sessions (pair challenges (pair capabilities credentials))))
end state

abbrev RequestTy : Ty := (.product PrincipalTy (.product N (.product N (.product N (.product N (.product N (.product Bytes (.product Bytes (.product DescriptorTy (.product S (.product Bytes N)))))))))))
namespace Request
def principal (x : C a RequestTy) : C a PrincipalTy := x.compose (fst identity)
def preTime (x : C a RequestTy) : C a N := x.compose (fst (snd identity))
def authTime (x : C a RequestTy) : C a N := x.compose (fst (snd (snd identity)))
def expiryTime (x : C a RequestTy) : C a N := x.compose (fst (snd (snd (snd identity))))
def finalTime (x : C a RequestTy) : C a N := x.compose (fst (snd (snd (snd (snd identity)))))
def accessTime (x : C a RequestTy) : C a N := x.compose (fst (snd (snd (snd (snd (snd identity))))))
def fresh (x : C a RequestTy) : C a Bytes := x.compose (fst (snd (snd (snd (snd (snd (snd identity)))))))
def target (x : C a RequestTy) : C a Bytes := x.compose (fst (snd (snd (snd (snd (snd (snd (snd identity))))))))
def descriptor (x : C a RequestTy) : C a DescriptorTy := x.compose (fst (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))
def rowId (x : C a RequestTy) : C a S := x.compose (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))
def action (x : C a RequestTy) : C a Bytes := x.compose (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))
def seconds (x : C a RequestTy) : C a N := x.compose (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))
def make (principal : C a PrincipalTy) (preTime : C a N) (authTime : C a N) (expiryTime : C a N) (finalTime : C a N) (accessTime : C a N) (fresh : C a Bytes) (target : C a Bytes) (descriptor : C a DescriptorTy) (rowId : C a S) (action : C a Bytes) (seconds : C a N) : C a RequestTy := (pair principal (pair preTime (pair authTime (pair expiryTime (pair finalTime (pair accessTime (pair fresh (pair target (pair descriptor (pair rowId (pair action seconds)))))))))))
end Request

abbrev Input := Ty.product stateTy RequestTy
abbrev Result := Ty.product .nat (.product stateTy (.option EntryTy))
abbrev Fallible (a : Ty) := Ty.sum .nat a

def machineMax : Nat := 2 ^ 63 - 1
def emptyBytes : Checked Bytes := Library.sequence []
def bytes (s : String) : Checked Bytes := Library.sequence (s.toUTF8.toList.map (fun b => .nat b.toNat))
def scalar (n : Int) : C a S := constant (Library.Scalar.integer n)
def asSigned (n : C a N) : C a S := pair (bool false) n
def sEqual (a b : C x S) : C x .boolean := (pair a b).compose
  ⟨DomainScalar.signedEqual.code, DomainScalar.signedEqual.model, DomainScalar.signedEqual.correct⟩
def sLe (a b : C x S) : C x .boolean := (pair a b).compose
  ⟨DomainScalar.signedLE.code, DomainScalar.signedLE.model, DomainScalar.signedLE.correct⟩
def sAdd (a b : C x S) : C x S := (pair a b).compose
  ⟨DomainScalar.rawAdd.code, DomainScalar.rawAdd.model, DomainScalar.rawAdd.correct⟩
def none : C a (.option b) := constant (.left .unit)
def empty : C a (.list b) := constant (Library.sequence [])
def failure (code : Nat) : C a (Fallible b) := left (small code)
def success (value : C a b) : C a (Fallible b) := right value
def require (f : C a (Fallible b)) (g : C (.product b a) (Fallible c)) : C a (Fallible c) :=
  branch f (left (fst identity)) g
def demand (f : C a (.option b)) (code : Nat) : C a (Fallible b) :=
  branch f (failure code) (success (fst identity))
def isSome (f : C a (.option b)) : C a .boolean := branch f (bool false) (bool true)
def guard (test : C a .boolean) (code : Nat) (next : C a (Fallible b)) : C a (Fallible b) :=
  choose test next (failure code)
def sameOwner (a b : C x EntryTy) : C x .boolean :=
  both (sEqual (Entry.subject a) (Entry.subject b)) (sEqual (Entry.tenant a) (Entry.tenant b))
def replaceEntry (r : C a EntryTy) (rows : C a (.list EntryTy)) : C a (.list EntryTy) :=
  fold rows empty (let outer := snd (snd identity)
    cons (choose (equalBytes (Entry.digest (fst identity)) (Entry.digest (outer.compose r)))
      (outer.compose r) (fst identity)) (fst (snd identity)))
def findEntry (key : C a Bytes) (rows : C a (.list EntryTy)) : C a (.option EntryTy) :=
  fold rows none (choose (equalBytes (Entry.digest (fst identity)) ((snd (snd identity)).compose key))
    (right (fst identity)) (fst (snd identity)))
def withRevoked (r : C a EntryTy) : C a EntryTy :=
  Entry.make (Entry.digest r) (Entry.subject r) (Entry.tenant r) (Entry.role r)
    (Entry.expires r) (Entry.epoch r) (scalar 1) (Entry.resource r) (Entry.rowId r)
    (Entry.action r) (Entry.parent r) (Entry.issuer r)

def epochs (x : Checked stateTy) := x.parts.1
def sessions (x : Checked stateTy) := x.parts.2.parts.1
def challenges (x : Checked stateTy) := x.parts.2.parts.2.parts.1
def capabilities (x : Checked stateTy) := x.parts.2.parts.2.parts.2.parts.1
def credentials (x : Checked stateTy) := x.parts.2.parts.2.parts.2.parts.2

end Ral.AuthorityLifecycle
