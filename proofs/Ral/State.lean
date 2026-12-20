import Ral.Machine

namespace Ral

theorem Environment.read_after_write (env : Environment context) (address : Var context type)
    (value : Checked type) : Environment.update env address value address = value := by
  induction address with
  | zero => rfl
  | successor address ih =>
    exact ih (fun v => env (.successor v)) value

theorem Environment.write_preserves_other (env : Environment context) (address : Var context type)
    (value : Checked type) (other : Var context otherType) (different : other.index ≠ address.index) :
    Environment.update env address value other = env other := by
  induction address with
  | zero =>
    cases other with
    | zero => exact False.elim (different rfl)
    | successor other => rfl
  | successor address ih =>
    cases other with
    | zero => rfl
    | successor other =>
      apply ih (fun v => env (.successor v)) value other
      intro same
      exact different (congrArg Nat.succ same)

end Ral
