import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Amplifying a vanishing per-coordinate error
All integrals below are taken against the given reference measure.
For the geometric problem use Lebesgue measure and the coordinate functions.
The raw matrix is the covariance when those functions have mean zero.
No estimate on log-concave laws is postulated as a theorem. -/

noncomputable section
open MeasureTheory Filter
namespace Slicing.Amplify

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
  (f : α → ℝ) {d : ℕ} (X : α → Fin d → ℝ)

def iid (k : ℕ) : Measure (Fin k → α) := Measure.pi (fun _ : Fin k => μ)

def tensor (k : ℕ) (x : Fin k → α) : ℝ := ∏ a, f (x a)

def entropy : ℝ := -(∫ x, f x * Real.log (f x) ∂μ)

def second : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ x, f x * (X x i * X x j) ∂μ

def tensorSecond (k : ℕ) : Matrix (Fin d × Fin k) (Fin d × Fin k) ℝ :=
  Matrix.of fun ia jb =>
    ∫ x, tensor f k x * (X (x ia.2) ia.1 * X (x jb.2) jb.1) ∂iid μ k

theorem tensor_mass (hm : (∫ x, f x ∂μ) = 1) (k : ℕ) :
    (∫ x, tensor f k x ∂iid μ k) = 1 := by
  unfold iid tensor
  rw [integral_fintype_prod_eq_pow, hm, one_pow]

omit [MeasurableSpace α] in
private lemma marked {k : ℕ} (a : Fin k) (g : α → ℝ) (x : Fin k → α) :
    tensor f k x * g (x a) =
      ∏ i, (f (x i) * (if i = a then g (x i) else 1)) := by
  rw [Finset.prod_mul_distrib]
  simp [tensor]

private theorem markIntegral (hm : (∫ x, f x ∂μ) = 1)
    {k : ℕ} (a : Fin k) (g : α → ℝ) :
    (∫ x, tensor f k x * g (x a) ∂iid μ k) = ∫ x, f x * g x ∂μ := by
  simp_rw [marked f a g]
  unfold iid
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin k => α)
    (fun i x => f x * (if i = a then g x else 1))]
  rw [Finset.prod_eq_single a]
  · simp
  · intro i _ hi
    simpa only [if_neg hi, mul_one] using hm
  · simp

private theorem markIntegrable (hf : Integrable f μ)
    {k : ℕ} (a : Fin k) (g : α → ℝ) (hg : Integrable (fun x => f x * g x) μ) :
    Integrable (fun x => tensor f k x * g (x a)) (iid μ k) := by
  simp_rw [marked f a g]
  apply Integrable.fintype_prod (μ := fun _ : Fin k => μ)
    (f := fun i x => f x * (if i = a then g x else 1))
  intro i
  by_cases hi : i = a
  · simpa [hi] using hg
  · simpa [hi] using hf

omit [MeasurableSpace α] in
/-- This identity also holds where at least one of the factors vanishes. -/
private lemma tensorEntropyIntegrand (k : ℕ) (x : Fin k → α) :
    tensor f k x * Real.log (tensor f k x) =
      ∑ a, tensor f k x * Real.log (f (x a)) := by
  by_cases ht : tensor f k x = 0
  · simp [ht]
  rw [← Finset.mul_sum]
  congr 1
  apply Real.log_prod
  intro i hi h
  exact ht (Finset.prod_eq_zero hi h)

theorem entropy_tensor (hm : (∫ x, f x ∂μ) = 1)
    (hf : Integrable f μ) (hh : Integrable (fun x => f x * Real.log (f x)) μ)
    (k : ℕ) : entropy (iid μ k) (tensor f k) = (k : ℝ) * entropy μ f := by
  unfold entropy
  simp_rw [tensorEntropyIntegrand]
  rw [integral_finsetSum _ (fun i _ => markIntegrable μ f hf i _ hh)]
  simp_rw [markIntegral μ f hm (g := fun x => Real.log (f x))]
  simp

theorem tensor_mean_zero (hm : (∫ x, f x ∂μ) = 1)
    (hz : ∀ i, (∫ x, f x * X x i ∂μ) = 0) {k : ℕ} (i : Fin d) (a : Fin k) :
    (∫ x, tensor f k x * X (x a) i ∂iid μ k) = 0 :=
  (markIntegral μ f hm a (fun x => X x i)).trans (hz i)

theorem second_tensor (hm : (∫ x, f x ∂μ) = 1)
    (hz : ∀ i, (∫ x, f x * X x i ∂μ) = 0) (k : ℕ) :
    tensorSecond μ f X k = Matrix.blockDiagonal (fun _ : Fin k => second μ f X) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hab : a = b
  · subst b
    rw [Matrix.blockDiagonal_apply_eq]
    exact markIntegral μ f hm a (fun x => X x i * X x j)
  rw [Matrix.blockDiagonal_apply_ne _ _ _ hab]
  let G : Fin k → α → ℝ := fun l x =>
    f x * ((if l = a then X x i else 1) * (if l = b then X x j else 1))
  have hh (x : Fin k → α) : tensor f k x * (X (x a) i * X (x b) j) =
      ∏ l, G l (x l) := by
    simp only [G, Finset.prod_mul_distrib]
    simp [tensor]
  change (∫ x, tensor f k x * (X (x a) i * X (x b) j) ∂iid μ k) = 0
  simp_rw [hh]
  unfold iid
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin k => α) G]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simpa [G, hab] using hz i

/-- Integrability in addition to the numerical second-moment formulas. -/
theorem tensor_moments (hf : Integrable f μ)
    (h1 : ∀ i, Integrable (fun x => f x * X x i) μ)
    (h2 : ∀ i j, Integrable (fun x => f x * (X x i * X x j)) μ)
    {k : ℕ} (i j : Fin d) (a b : Fin k) :
    Integrable (fun x => tensor f k x * (X (x a) i * X (x b) j)) (iid μ k) := by
  let G : Fin k → α → ℝ := fun l x =>
    f x * ((if l = a then X x i else 1) * (if l = b then X x j else 1))
  have hh (x : Fin k → α) : tensor f k x * (X (x a) i * X (x b) j) =
      ∏ l, G l (x l) := by
    simp only [G, Finset.prod_mul_distrib]
    simp [tensor]
  simp_rw [hh]
  apply Integrable.fintype_prod (μ := fun _ : Fin k => μ) (f := G)
  intro l
  by_cases ha : l = a <;> by_cases hb : l = b
  · simpa only [G, if_pos ha, if_pos hb] using h2 i j
  · simpa only [G, if_pos ha, if_neg hb, mul_one] using h1 i
  · simpa only [G, if_neg ha, if_pos hb, one_mul] using h1 j
  · simpa only [G, if_neg ha, if_neg hb, mul_one] using hf

theorem logdet_tensor (hm : (∫ x, f x ∂μ) = 1)
    (hz : ∀ i, (∫ x, f x * X x i ∂μ) = 0) (k : ℕ) :
    Real.log (tensorSecond μ f X k).det = (k : ℝ) * Real.log (second μ f X).det := by
  rw [second_tensor μ f X hm hz, Matrix.det_blockDiagonal, Finset.prod_const]
  simp [Real.log_pow]

/-- The sublinear error need only be small along an unbounded subsequence. -/
theorem remove_error (d : ℕ) (gap : ℝ) (err : ℕ → ℝ)
    (small : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ err (d*k) < (k : ℝ) * ε)
    (bound : ∀ k : ℕ, 0 < k → (k : ℝ) * gap ≤ err (d*k)) : gap ≤ 0 := by
  by_contra! h
  obtain ⟨k,hk,hs⟩ := small gap h
  exact (not_lt_of_ge (bound k hk)) hs

theorem sublinear_small (hd : 0 < d) (err : ℕ → ℝ)
    (small : Tendsto (fun n : ℕ => err n / (n : ℝ)) atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ err (d*k) < (k : ℝ) * ε := by
  intro ε hε
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small.eventually
    (gt_mem_nhds (div_pos hε hd')))
  let k := N+1
  have hk : 0 < k := Nat.succ_pos _
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hx : N ≤ d*k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left k hd)
  have hh : err (d*k) / ((d*k : ℕ) : ℝ) < ε / d := hN _ hx
  rw [Nat.cast_mul, div_lt_div_iff₀ (mul_pos hd' hk') hd'] at hh
  refine ⟨k,hk,?_⟩
  apply lt_of_mul_lt_mul_right _ hd'.le
  nlinarith

/-- A sublinear logarithmic error for the actual Cartesian powers implies
the exact entropy inequality.  The hypotheses include the power bounds. -/
theorem entropy_amplification (hd : 0 < d)
    (hm : (∫ x, f x ∂μ) = 1) (hf : Integrable f μ)
    (hh : Integrable (fun x => f x * Real.log (f x)) μ)
    (hz : ∀ i, (∫ x, f x * X x i ∂μ) = 0)
    (err : ℕ → ℝ)
    (small : Tendsto (fun n : ℕ => err n / (n : ℝ)) atTop (nhds 0))
    (bound : ∀ k : ℕ, 0 < k →
      Real.log (tensorSecond μ f X k).det + ((d*k : ℕ) : ℝ) * Real.log 12
      - 2 * entropy (iid μ k) (tensor f k) ≤ err (d*k)) :
    Real.log (second μ f X).det + (d : ℝ) * Real.log 12 ≤ 2 * entropy μ f := by
  apply sub_nonpos.mp
  apply remove_error d _ err (sublinear_small hd err small)
  intro k hk
  have h := bound k hk
  rw [entropy_tensor μ f hm hf hh, logdet_tensor μ f X hm hz, Nat.cast_mul] at h
  nlinarith

end Slicing.Amplify
