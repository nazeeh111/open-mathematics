import Direct.ExplainLeak

/-! Finding a nearly complete hitting set at inverse-size error. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Table

variable {I E J K : Type} [Fintype I] [Fintype E] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Field K] {U : Table I E} {t : ℕ}
  {S : Finset I} {T : Finset J} {p : Finset I → Finset J → K}
  {m : Map J Bool} {b : Bool}

/-- Absolute leakage at most 4^(-t) on the uniform product cube. -/
def Accurate (U : Table I E) (t : ℕ) (p : Finset I → Finset J → K)
    (m : Map J Bool) (b : Bool) : Prop :=
  U.leakage p m b * 4^t ≤ size I * size J

theorem Thin.two (h : U.Thin t) (top : Top p S T)
    (short : S.card + T.card < t) (good : U.Accurate t p m b) :
    (U.misses S).card ≤ 2 := by
  have cmp : 2^(2+t+S.card+T.card) ≤ (4:ℕ)^t * 2 := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < size I * size J :=
    Nat.mul_pos Fintype.card_pos Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← mul_assoc, mul_comm 2]
  refine (h.leak top (by omega) m b).trans ((Nat.mul_le_mul_left _ cmp).trans ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ good

/-- A witness polynomial of degree below t yields a small set hitting
all but at most two rows, by taking a maximal raw coefficient. -/
theorem Thin.obtain_hit (h : U.Thin t) (low : totalBelow t p)
    (ne : ∃ X Z, p X Z ≠ 0) (good : U.Accurate t p m b) :
    ∃ S T, Top p S T ∧ S.card + T.card < t ∧ (U.misses S).card ≤ 2 := by
  obtain ⟨S,T,top,sh⟩ := pick_top low ne
  exact ⟨S,T,top,sh,h.two top sh good⟩

end Table

end Direct.Explain
