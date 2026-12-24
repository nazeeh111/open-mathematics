import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The linear algebra and entrywise calculations for normalization. In spectral
coordinates the form is nonpositive on a hyperplane. Removing the positive
direction given by the variational solution therefore leaves a PSD difference.
-/

noncomputable section

namespace Cubic.Normalization

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {H U : Matrix S S ℝ} {d a : S → ℝ} {c : ℝ}

private lemma hyperplane_nonpos (he : H = U * diagonal d * Uᵀ) {k : S}
    (hk : ∀ i, i ≠ k → d i ≤ 0)
    (z : S → ℝ) (hz : (Uᵀ *ᵥ z) k = 0) :
    z ⬝ᵥ H *ᵥ z ≤ 0 := by
  rw [he, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z U, ← mulVec_transpose]
  refine sum_nonpos fun i _ => ?_
  rw [mulVec_diagonal]
  by_cases hi : i = k
  · simp [hi, hz]
  · linarith only [mul_nonpos_of_nonpos_of_nonneg (hk i hi) (sq_nonneg ((Uᵀ *ᵥ z) i))]

theorem form_upper (hs : Hᵀ = H) (he : H = U * diagonal d * Uᵀ)
    {k : S} (hk : ∀ i, i ≠ k → d i ≤ 0)
    (hc : 0 < c) {x : S → ℝ} (hxa : x ⬝ᵥ a = 1) (hx : H *ᵥ x = c • a)
    (y : S → ℝ) : y ⬝ᵥ H *ᵥ y ≤ c * (a ⬝ᵥ y) ^ 2 := by
  let α := (Uᵀ *ᵥ x) k
  let β := (Uᵀ *ᵥ y) k
  have hxx : x ⬝ᵥ H *ᵥ x = c := by
    rw [hx, dotProduct_smul, hxa, smul_eq_mul, mul_one]
  have hyx : y ⬝ᵥ H *ᵥ x = c * (a ⬝ᵥ y) := by
    rw [hx, dotProduct_smul, smul_eq_mul, dotProduct_comm y a]
  have hxy : x ⬝ᵥ H *ᵥ y = c * (a ⬝ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm, hyx]
  have hα : α ≠ 0 := fun h =>
    (not_le.mpr hc) (hxx ▸ hyperplane_nonpos he hk x h)
  have hz : (Uᵀ *ᵥ (α • y - β • x)) k = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
    exact sub_eq_zero.mpr (mul_comm α β)
  have hq := hyperplane_nonpos he hk _ hz
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hxx, hyx, hxy] at hq
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hα)
  linarith only [hq, mul_nonneg hc.le (sq_nonneg (β - α * (a ⬝ᵥ y)))]

/-- The difference of the rank-one majorant and the rescaled original form. -/
noncomputable def difference (H : Matrix S S ℝ) (a : S → ℝ) (c : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => a i * a j - c⁻¹ * H i j

omit [DecidableEq S] in
theorem difference_nonneg (hc : 0 < c)
    (hform : ∀ y, y ⬝ᵥ H *ᵥ y ≤ c * (a ⬝ᵥ y) ^ 2)
    (y : S → ℝ) : 0 ≤ y ⬝ᵥ difference H a c *ᵥ y := by
  have hmul : difference H a c *ᵥ y = (a ⬝ᵥ y) • a - c⁻¹ • H *ᵥ y := by
    funext i
    simp only [difference, mulVec, of_apply, dotProduct, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_mul, sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  rw [hmul, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm y a, sub_nonneg, inv_mul_le_iff₀ hc, ← pow_two]
  exact hform y

/-- At a zero coordinate, the maximizing equation kills interactions with
the support. The spectral bound kills interactions with other zero coordinates. -/
theorem zero_row (hn : ∀ i j, 0 ≤ H i j)
    (hx : H *ᵥ (fun i => a i ^ 2) = c • a)
    (hform : ∀ y, y ⬝ᵥ H *ᵥ y ≤ c * (a ⬝ᵥ y) ^ 2)
    (i j : S) (hi : a i = 0) : H i j = 0 := by
  by_cases hj : a j = 0
  · have h := hform (Pi.single i 1 + Pi.single j 1)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one,
      single_one_dotProduct, dotProduct_single_one, transpose_apply, hi, hj, add_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    linarith only [h, hn i j, hn j i, hn i i, hn j j]
  · have hsum : ∑ l, H i l * a l ^ 2 = 0 := by
      have he : ∑ l, H i l * a l ^ 2 = c * a i := congrFun hx i
      rw [he, hi, mul_zero]
    have hz := (sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (hn i l) (sq_nonneg (a l)))).mp hsum j (mem_univ _)
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero 2 hj)

/-- Zero rows are filled with ones. These coordinates have zero mass. -/
noncomputable def kernel (H : Matrix S S ℝ) (a : S → ℝ) (c : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => if a i = 0 ∨ a j = 0 then 1 else H i j / (c * a i * a j)

omit [Fintype S] [DecidableEq S] in
theorem kernel_nonneg (hn : ∀ i j, 0 ≤ H i j) (ha : ∀ i, 0 ≤ a i)
    (hc : 0 < c) (i j : S) : 0 ≤ kernel H a c i j := by
  simp only [kernel, of_apply]
  split
  · exact zero_le_one
  · exact div_nonneg (hn i j) (mul_nonneg (mul_nonneg hc.le (ha i)) (ha j))

omit [Fintype S] [DecidableEq S] in
theorem kernel_symm (hs : ∀ i j, H i j = H j i) (a : S → ℝ) (c : ℝ) (i j : S) :
    kernel H a c i j = kernel H a c j i := by
  simp only [kernel, of_apply]
  simp only [or_comm, hs i j, mul_right_comm c (a i) (a j)]

omit [Fintype S] [DecidableEq S] in
theorem kernel_factor (hs : ∀ i j, H i j = H j i)
    (hz : ∀ i j, a i = 0 → H i j = 0) (hc : 0 < c) (i j : S) :
    H i j = c * a i * a j * kernel H a c i j := by
  by_cases hi : a i = 0
  · simp [hz i j hi, hi]
  by_cases hj : a j = 0
  · simp [hs i j, hz j i hj, hj]
  simp only [kernel, of_apply, hi, hj, or_self, if_false]
  exact (mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero hc.ne' hi) hj)).symm

omit [DecidableEq S] in
theorem kernel_row (hc : 0 < c) (ha : ∑ i, a i ^ 3 = 1)
    (hx : H *ᵥ (fun i => a i ^ 2) = c • a)
    (hf : ∀ i j, H i j = c * a i * a j * kernel H a c i j) (i : S) :
    ∑ j, a j ^ 3 * kernel H a c i j = 1 := by
  by_cases hi : a i = 0
  · simp [kernel, hi, ha]
  apply mul_left_cancel₀ (mul_ne_zero hc.ne' hi)
  rw [mul_one, Finset.mul_sum]
  refine Eq.trans ?_ (show (H *ᵥ (fun j => a j ^ 2)) i = c * a i from congrFun hx i)
  refine sum_congr rfl fun j _ => ?_
  change c * a i * (a j ^ 3 * kernel H a c i j) = H i j * a j ^ 2
  rw [hf i j]
  ring

theorem kernel_centered (hc : 0 < c) (i j : S) :
    (diagonal (fun i => (a i)⁻¹) * difference H a c * diagonal (fun i => (a i)⁻¹)) i j =
      1 - kernel H a c i j := by
  rw [mul_diagonal, diagonal_mul]
  by_cases hi : a i = 0
  · simp [kernel, hi]
  by_cases hj : a j = 0
  · simp [kernel, hj]
  simp only [difference, kernel, of_apply, hi, hj, or_self, if_false]
  field_simp [hc.ne', hi, hj]
  ring

end Cubic.Normalization
