import Direct.ExplainChange
import Direct.ExplainRank

/-! Many mask assignments retain full residual raw degree. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Field K] {p : Finset I → Finset J → K} {S : Finset I} {d : ℕ}

/-- On many masks there is a raw monomial of full residual degree.
On each such mask any fixed value has a large complement. -/
theorem active_slices (ok : live p S) (low : totalBelow (d+1) p) (pos : 0 < left p S) :
    ∃ A : Finset J → Prop,
      (2:ℚ)^S.card * 2^left p S ≤ prob A * 2^d ∧
      ∀ Z, A Z → 1 ≤ disagree p S Z * 2^left p S := by
  obtain ⟨U,T,sub,top,eq,bd⟩ := highest ok low
  refine ⟨fun Z => raw p U Z ≠ 0,?_,?_⟩
  · have a : 1 ≤ prob (fun Z => raw p U Z ≠ 0) * 2^T.card :=
      frequent (plentiful top.nonzero)
    have le : (2:ℚ)^(T.card+U.card) ≤ 2^d :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← pow_add, ← eq]
    calc
      _ = 1 * (2:ℚ)^U.card := (one_mul _).symm
      _ ≤ prob (fun Z => raw p U Z ≠ 0) * 2^T.card * 2^U.card :=
        mul_le_mul_of_nonneg_right a (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← pow_add]
        exact mul_le_mul_of_nonneg_left le (prob_pos _)
  intro Z hz
  have h : (U \ S).card = left p S := by
    have := card_sdiff_add_card_eq_card sub
    omega
  rw [disagree,← mean_right,← mean_const (I := I) 1]
  apply mean_mono
  intro Y
  have best : maximal (diff p S Z) (U \ S) := diff_top sub (top.at_mask hz)
  have a := minus_maximal best (by omega) (diff p S Z Y)
  have e := plentiful a
  simp only [sub_ne_zero,h] at e
  exact frequent e

end Walk

end Direct.Explain
