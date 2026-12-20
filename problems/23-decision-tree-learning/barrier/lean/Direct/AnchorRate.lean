import Direct.AnchorCoin
import Direct.AnchorPoint

/-! Combining the two independent uniform tables for every anchor. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I : Type} [DecidableEq I] [Fintype I]

theorem mass_formula (p : sample I → Prop) :
    ratMass p * (trials I : ℚ)^2 = ∑ a : Input I, cnt (fun y => p (a,y)) := by
  have nz : 0 < trials I := Fintype.card_pos
  unfold ratMass pairSet cnt
  rw [div_mul_cancel₀ _ (by positivity),← sum_boole,Fintype.sum_prod_type]

theorem mass_swap (p : sample I → Prop) :
    ratMass (fun w : sample I => p (w.2,w.1)) = ratMass p := by
  have nz : 0 < trials I := Fintype.card_pos
  apply mul_right_cancel₀ (show (trials I : ℚ)^2 ≠ 0 by positivity)
  rw [mass_formula,mass_formula]
  unfold cnt
  rw [sum_comm]

theorem mass_join (p q : sample I → Prop) :
    ratMass (fun w => p w ∨ q w) ≤ ratMass p + ratMass q := by
  have sub : pairSet (fun w => p w ∨ q w) ⊆ pairSet p ∪ pairSet q := by
    intro w hw
    simp [pairSet] at hw ⊢
    exact hw
  unfold ratMass
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

theorem scarce_all (p : Input I → DT I) (fr : ∀ a, fresh (p a)) (n z : ℕ) :
    ratMass (fun w => scarce n z (p w.1) w.2) ≤ toss n z := by
  have nz : 0 < trials I := Fintype.card_pos
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < (trials I : ℚ)^2 by positivity)
  rw [mass_formula]
  calc
    _ ≤ ∑ _a : Input I, (trials I : ℚ) * toss n z :=
      sum_le_sum fun a _ => scarce_bound (fr a) n z
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      unfold trials
      ring

end Hunt

end Direct.Anchor
