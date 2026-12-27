import Direct.TwinFlip
import Mathlib.Tactic.Ring

/-! Uniform mass bound for the reward of a depth prefix. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot
variable {I : Type} [DecidableEq I] [Fintype I]
  {i : I} {p : Bool} {u : Bool → Test I}

def total (d : ℕ) (t : Test I) := ∑ x, reward d t x

theorem combine (fr : fresh (.ask i p u)) (d : ℕ) :
    2 * total (d+1) (.ask i p u) =
      gain p false * total d (u false) + gain p true * total d (u true) := by
  unfold total
  rw [two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp (turn i) (reward (d+1) (.ask i p u))]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun x _ => paired fr x d)

theorem expectation (d : ℕ) {t : Test I} (fr : fresh t) :
    2^d * total d t ≤ 3^d * Fintype.card (I → Bool) := by
  induction d generalizing t with
  | zero => simp [total,reward]
  | succ d ih =>
    cases t with
    | stop b => simp [total,reward]
    | ask j q a =>
      have h := combine fr d
      rw [fresh] at fr
      have z : gain q false + gain q true = 3 := by cases q <;> decide
      let N := Fintype.card (I → Bool)
      calc
        _ = 2^d * (2 * total (d+1) (.ask j q a)) := by ring
        _ = gain q false * (2^d * total d (a false)) +
            gain q true * (2^d * total d (a true)) := by rw [h]; ring
        _ ≤ gain q false * (3^d*N) + gain q true * (3^d*N) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fr.1 false)))
            (Nat.mul_le_mul_left _ (ih (fr.1 true)))
        _ = (gain q false + gain q true) * (3^d*N) := by ring
        _ = _ := by rw [z]; dsimp [N]; ring

end Direct.Twin
