import Monotone.Tribes

/-! Local clipping and the common certificate bound for a scaled list.
All weights and endpoint values in these lemmas are rational. -/
namespace CubeTree.Scaling
open Finset

def clipped (r x : ℚ) := max (-(1+r)) (min (1+r) x)

theorem gain (r x y a : ℚ) (cap : a ≤ 1)
    (increase : a ≤ y-x) (middle : (-r ≤ x ∧ x ≤ r) ∨ (-r ≤ y ∧ y ≤ r)) :
    a ≤ clipped r y - clipped r x := by
  unfold clipped
  rcases middle with h|h
  · rw [min_eq_right (show x ≤ 1+r by linarith), max_eq_right (show -(1+r) ≤ x by linarith)]
    have low : a+x ≤ min (1+r) y := le_min (by linarith) (by linarith)
    exact (le_sub_iff_add_le).mpr (low.trans (le_max_right _ _))
  rw [min_eq_right (show y ≤ 1+r by linarith), max_eq_right (show -(1+r) ≤ y by linarith)]
  rw [le_sub_comm]
  exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))

variable {I J : Type} [Fintype I] [Fintype J]

theorem allocation (a : I → ℚ) (b : I → J → ℚ)
    (share : ∀ i, ∑ j, b i j = 1)
    (cap : ∀ j, (∑ i, b i j * a i) ≤ 4 * Fintype.card J) :
    (∑ i, a i) ≤ 4 * (Fintype.card J : ℚ)^2 := by
  calc
    _ = ∑ j, ∑ i, b i j * a i := by
      rw [sum_comm]
      simp [← sum_mul, share]
    _ ≤ ∑ _j : J, 4 * (Fintype.card J : ℚ) := sum_le_sum fun j _ => cap j
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

omit [Fintype I] in
theorem endpoint (a c : I → ℚ) (S : Finset I) (nn : ∀ i, 0 ≤ a i)
    (pay : ∀ i, min 1 (c i) ≤ a i)
    (movement : 1 ≤ ∑ i ∈ S, c i) : 1 ≤ ∑ i ∈ S, a i := by
  classical
  by_cases h : ∃ i ∈ S, 1 ≤ c i
  · obtain ⟨i,hi,large⟩ := h
    exact le_trans (by simpa [min_eq_left large] using pay i : 1 ≤ a i)
      (single_le_sum (fun k _ => nn k) hi)
  push_neg at h
  refine movement.trans (sum_le_sum fun i hi => ?_)
  simpa [min_eq_right (h i hi).le] using pay i

theorem union_bound [Nonempty J] (u v r : J → ℚ)
    (margin : ∀ j, r j < 1)
    (integral : ∀ j, 4 * (Fintype.card J : ℚ) * u j ≤ v j)
    (range : ∀ j, v j ≤ 2*(1+r j)) :
    (∑ j, u j) < 1 := by
  have point (j : J) (_ : j ∈ (univ : Finset J)) :
      (Fintype.card J : ℚ)*u j < 1 := by linarith [margin j, integral j, range j]
  have all := sum_lt_sum_of_nonempty univ_nonempty point
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at all
  have pos : 0 < (Fintype.card J : ℚ) := by exact_mod_cast Fintype.card_pos
  exact lt_of_mul_lt_mul_left all pos.le

end CubeTree.Scaling
