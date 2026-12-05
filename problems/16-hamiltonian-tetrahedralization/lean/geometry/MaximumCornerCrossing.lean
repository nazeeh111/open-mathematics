import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In dimension three, the simplex opposite coordinate i below is the
triangle with vertices z and the other two coordinate basis points. The
same argument is valid for an arbitrary finite coordinate set. -/
namespace MaximumCornerCrossing
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- A point strictly between zero and a belongs to the relative interior
in positive barycentric coordinates of z and all basis points other than i. -/
def StrictCross (i : ι) (a z : ι → ℝ) : Prop :=
  ∃ s t : ℝ, ∃ r : ι → ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ r i = 0 ∧
    (∀ j, j ≠ i → 0 < r j) ∧ t + ∑ j, r j = 1 ∧
    ∀ j, s * a j = t * z j + r j

/-- The facet constants satisfy d_i a_ii = S(a_i)-1. Strict support at z for at least one row
and the strict cross inequalities are the only geometric inputs. A single
positive coordinate of z is enough, even if other coordinates vanish. -/
theorem exists_strict_cross (a : ι → ι → ℝ) (z d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hdiag : ∀ i, 0 < a i i)
    (hnorm : ∀ i, d i * a i i = (∑ j, a i j) - 1)
    (hoff : ∀ i j, j ≠ i → d i * a i i < d j * a i j)
    (hsupport : ∃ i, (∑ j, z j) - 1 < d i * z i)
    (hz : ∃ i, 0 < z i) : ∃ i, (∀ j, d j * z j ≤ d i * z i) ∧ StrictCross i (a i) z := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => d j * z j)
    ⟨k,Finset.mem_univ _⟩
  have hm (j : ι) : d j * z j ≤ d i * z i := hmax j (Finset.mem_univ _)
  have hzi : 0 < z i := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (hd k) hk) (hm k)) (hd i).le
  let t := a i i / z i
  have ht : 0 < t := div_pos (hdiag i) hzi
  have htz : t * z i = a i i := div_mul_cancel₀ _ hzi.ne'
  let r := fun j => a i j - t * z j
  have hri : r i = 0 := by simp [r,htz]
  have hr (j : ι) (hji : j ≠ i) : 0 < r j := by
    have h1 := mul_lt_mul_of_pos_right (hoff i j hji) hzi
    have h2 := mul_le_mul_of_nonneg_right (hm j) (hdiag i).le
    have prod : d j * (a i i * z j) < d j * (a i j * z i) := by nlinarith only [h1,h2]
    have h := lt_of_mul_lt_mul_left prod (hd j).le
    dsimp [r,t]
    apply sub_pos.mpr
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hzi).mpr h
  let W := t + ∑ j, r j
  have sumr : (∑ j, r j) = (∑ j, a i j) - t * ∑ j, z j := by
    simp [r,Finset.sum_sub_distrib,Finset.mul_sum]
  have Wlarge : 1 < W := by
    dsimp [W]
    rw [sumr]
    have rel : d i * (t * z i) = (∑ j, a i j) - 1 := htz ▸ hnorm i
    obtain ⟨l,hl⟩ := hsupport
    have strict := mul_lt_mul_of_pos_left (lt_of_lt_of_le hl (hm l)) ht
    nlinarith only [rel,strict]
  have Wpos : 0 < W := lt_trans zero_lt_one Wlarge
  refine ⟨i,hm,1/W,t/W,(fun j => r j/W),one_div_pos.mpr Wpos,?_,div_pos ht Wpos,?_,?_,?_,?_⟩
  · exact (div_lt_one Wpos).mpr Wlarge
  · simp [hri]
  · exact fun j hji => div_pos (hr j hji) Wpos
  · rw [← Finset.sum_div, ← add_div]
    exact div_self Wpos.ne'
  · intro j
    dsimp [r]
    field_simp


#print axioms exists_strict_cross
end MaximumCornerCrossing
