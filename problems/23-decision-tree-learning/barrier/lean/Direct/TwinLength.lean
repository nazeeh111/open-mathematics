import Direct.TwinCorners
import Direct.PilotFront

/-! Reward of a surviving decision path with predicted responses. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot
variable {I : Type}

def fresh [DecidableEq I] : Test I → Prop
  | .stop _ => True
  | .ask i _ u => (∀ a, fresh (u a)) ∧ ∀ a x, i ∉ (u a).seen x

def length : Test I → (I → Bool) → ℕ
  | .stop _, _ => 0
  | .ask i _ u, x => 1 + length (u (x i)) x

def gain (p a : Bool) : ℕ := if p = a then 2 else 1

def reward : ℕ → Test I → (I → Bool) → ℕ
  | 0, _, _ => 1
  | _+1, .stop _, _ => 0
  | d+1, .ask i p u, x => gain p (x i) * reward d (u (x i)) x

abbrev errors (t : Test I) (x : I → Bool) : ℕ := t.toll (fun _ => true) x

theorem gain_two (b c : Bool) :
    2^(if true = true ∧ c ≠ b then 1 else 0 : ℕ) * gain b c = 2 := by
  cases b <;> cases c <;> decide

theorem survival {d : ℕ} {t : Test I} (x : I → Bool) (a : d ≤ length t x) :
    2^d ≤ 2^errors t x * reward d t x := by
  induction d generalizing t with
  | zero =>
    rw [pow_zero,reward,mul_one]
    exact Nat.one_le_pow _ _ (by decide)
  | succ d ih =>
    cases t with
    | stop b => simp [length] at a
    | ask i p u =>
      rw [length] at a
      have z := ih (t := u (x i)) (by omega)
      rw [pow_succ,errors,Test.toll,pow_add,reward]
      refine (Nat.mul_le_mul_right 2 z).trans_eq ?_
      conv_lhs => rhs; rw [← gain_two p (x i)]
      unfold errors
      ac_rfl

end Direct.Twin
