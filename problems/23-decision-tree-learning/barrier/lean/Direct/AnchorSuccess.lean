import Direct.AnchorChange

/-! A joint probability budget for output error and the size of the initial list. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I : Type} [DecidableEq I] [Fintype I]

theorem cnt_nonneg (p : Input I → Prop) : 0 ≤ cnt p := by
  apply sum_nonneg
  intro i _
  split <;> norm_num

/-- Markov on the error and the menu size, separately. -/
theorem divide_bad (r c : Input I → ℚ) (p : sample I → Prop)
    (R C : ℚ) (rpos : 0 < R) (cpos : 0 < C)
    (nc : ∀ a, 0 ≤ c a)
    (e : ∀ a, c a < C → r a * trials I = cnt (fun y => p (a,y))) :
    cnt (fun a => C ≤ c a ∨ R < r a) / trials I ≤
      (∑ a, c a) / (C * trials I) + ratMass p / R := by
  have nn : 0 < trials I := Fintype.card_pos
  have pos : 0 < (trials I : ℚ) := by exact_mod_cast nn
  have divone {a b : ℚ} (pos : 0 < b) (h : b ≤ a) : 1 ≤ a/b :=
    (le_div_iff₀ pos).mpr (by simpa using h)
  have one (a : Input I) :
      (if C ≤ c a ∨ R < r a then (1:ℚ) else 0) ≤
        c a / C + cnt (fun y => p (a,y)) / (R * trials I) := by
    have cr := div_nonneg (nc a) cpos.le
    have pr := div_nonneg (cnt_nonneg (fun y => p (a,y))) (mul_pos rpos pos).le
    split
    · rename_i h
      by_cases b : C ≤ c a
      · exact (divone cpos b).trans (le_add_of_nonneg_right pr)
      have gt := h.resolve_left b
      rw [← e a (not_le.mp b)]
      exact (divone (mul_pos rpos pos) (mul_le_mul_of_nonneg_right gt.le pos.le)).trans
        (le_add_of_nonneg_left cr)
    exact add_nonneg cr pr
  have s : cnt (fun a => C ≤ c a ∨ R < r a) ≤
      ∑ a, (c a / C + cnt (fun y => p (a,y)) / (R * trials I)) := by
    apply sum_le_sum
    intro a _
    by_cases h : C ≤ c a ∨ R < r a <;> simpa [h] using one a
  rw [sum_add_distrib] at s
  apply (div_le_div_of_nonneg_right s pos.le).trans
  rw [add_div]
  apply add_le_add
  · simp only [div_eq_mul_inv,← sum_mul,mul_inv_rev]
    exact le_of_eq (by ring)
  have f := mass_formula p
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← f]
  exact le_of_eq (by field_simp; ring)
end Hunt

end Direct.Anchor
