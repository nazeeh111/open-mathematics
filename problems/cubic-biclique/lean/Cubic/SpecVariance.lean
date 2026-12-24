import Cubic.SpecKernel

/-! The variance of every row of the centred kernel is bounded by the
fourth root of the fourth moment, including rows of weight zero. -/

noncomputable section
namespace Cubic.Spec

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S] {m : S → ℝ} {T : Matrix S S ℝ}

/-- Test the form at `(T v)ᵢ eᵢ − v`, using the bound of one on the diagonal. -/
lemma row_sq_le (h : QuadPos T) (hT : Tᵀ = T) (hd : ∀ i, T i i ≤ 1)
    (v : S → ℝ) (i : S) :
    ((T *ᵥ v) i) ^ 2 ≤ v ⬝ᵥ T *ᵥ v := by
  let a := (T *ᵥ v) i
  have t := h (a • (Pi.single i 1 : S → ℝ) - v)
  have hv : v ⬝ᵥ T i = a := dotProduct_comm _ _
  simp only [mulVec_sub, mulVec_smul, mulVec_single_one, hT, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, single_dotProduct, hv, one_mul,
    smul_eq_mul] at t
  dsimp only [a] at t
  nlinarith only [t, mul_le_mul_of_nonneg_left (hd i) (sq_nonneg ((T *ᵥ v) i))]

lemma entry_sq_le (h : QuadPos T) (hT : Tᵀ = T) (hd : ∀ i, T i i ≤ 1)
    (i j : S) : T i j ^ 2 ≤ 1 := by
  have t := row_sq_le h hT hd (Pi.single j 1) i
  rw [mulVec_single_one, single_dotProduct, one_mul, transpose_apply, transpose_apply] at t
  exact t.trans (hd j)

lemma variance_upper (h : QuadPos T) (hT : Tᵀ = T) (hd : ∀ i, T i i ≤ 1)
    (hm : ∀ i, 0 ≤ m i) {t : ℝ} (ht : 0 ≤ t) (hst : t ^ 4 = trace (weighted m T ^ 4))
    (i : S) : (∑ k, m k * T i k ^ 2) ≤ t := by
  let D := rootDiag m
  let x := D *ᵥ T i
  have hD : Dᵀ = D := rootDiag_symm m
  have hn : x ⬝ᵥ x = ∑ k, m k * T i k ^ 2 := by
    apply sum_congr rfl
    intro k _
    change (D *ᵥ T i) k * (D *ᵥ T i) k = _
    rw [← pow_two, show D = diagonal (fun k => Real.sqrt (m k)) from rfl,
      mulVec_diagonal, mul_pow, Real.sq_sqrt (hm k)]
  have hv : (T *ᵥ D *ᵥ x) i = x ⬝ᵥ x := by
    change T i ⬝ᵥ D *ᵥ x = _
    rw [dotProduct_mulVec, ← mulVec_transpose, hD]
  have hs : (x ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ weighted m T *ᵥ x := by
    change _ ≤ x ⬝ᵥ (D * T * D) *ᵥ x
    conv_rhs =>
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x D, ← mulVec_transpose, hD]
    rw [← hv]
    exact row_sq_le h hT hd (D *ᵥ x) i
  rw [← hn]
  by_cases hp : 0 < x ⬝ᵥ x
  · apply le_of_mul_le_mul_right _ hp
    rw [← pow_two]
    exact hs.trans (form_upper (weighted_symm hT m) ht hst x)
  · exact (le_of_not_gt hp).trans ht

lemma trace_two_upper (h : QuadPos T) (hT : Tᵀ = T) (hd : ∀ i, T i i ≤ 1)
    (hm : ∀ i, 0 ≤ m i) (hp : ∑ i, m i = 1)
    {t : ℝ} (ht : 0 ≤ t) (hst : t ^ 4 = trace (weighted m T ^ 4)) :
    trace (weighted m T ^ 2) ≤ t := by
  rw [weighted_trace_two hm hT]
  calc
    _ ≤ ∑ i, m i * t := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (variance_upper h hT hd hm ht hst i) (hm i)
    _ = t := by rw [← Finset.sum_mul, hp, one_mul]

end Cubic.Spec
