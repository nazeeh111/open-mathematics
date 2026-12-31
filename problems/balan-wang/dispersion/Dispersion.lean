import ProjectionBase
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

/-! Finite comparisons for the proof of the small-minor theorem.

Projection identities, the differentiated field formulas, the geometric
coefficients and limiting estimates are inputs when needed. No code is run
inside a theorem. -/

noncomputable section
namespace CriticalFrames.Dispersion
open Finset

variable {ι : Type*} [Fintype ι]

/-- Cancellation of the diagonal terms in the second derivative test. -/
theorem field_drift (r p : ℝ) :
    -(r - 1/2)*(p-r) - (p-r)*(1-p-r)/2 = (p-r)^2/2 := by
  ring

/-- The same first and second derivatives when summing over labels. -/
theorem drift_sum (p r : ι → ℝ) (tau : ℝ) :
    tau * ∑ i, (-(r i - 1/2)*(p i-r i) - (p i-r i)*(1-p i-r i)/2)
      = (tau/2) * ∑ i, (p i-r i)^2 := by
  simp_rw [field_drift]
  simp only [div_eq_mul_inv, ← sum_mul]
  ring

/-- Independent covariance plus drift at the unperturbed field, for
one entry of the matrix-valued derivative. The arguments in order are
P, its diagonal part, the sum of the two endpoint products, P² and
the product with the diagonal in the middle. -/
theorem projection_drift (p d u q v : ℝ) :
    ((p+d)/4-u/2-q/2+v)+(u/2-p/2-v+q/2)=(d-p)/4 := by
  ring

/-- For two nonnegative multipliers this is the scalar inequality
underlying the symmetric row-constrained maximization. -/
theorem supporting (u v b z m : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : m = (u+v)*b) :
    2*m*(z-b) ≤ (u+v)*(z^2-b^2) := by
  rw [hm]
  nlinarith only [mul_nonneg (add_nonneg hu hv) (sq_nonneg (z-b))]

/-- A matrix for which the stationary multiplier identity holds
maximizes the pairing over symmetric matrices with unit row bounds. -/
theorem row_maximum (a b z : ι → ι → ℝ) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i j, a i j = (v i+v j)*b i j)
    (hb : ∀ i j, b i j = b j i)
    (hz : ∀ i j, z i j = z j i)
    (hw : ∀ i, v i * (∑ j, (z i j)^2) ≤ v i * (∑ j, (b i j)^2)) :
    ∑ i, ∑ j, a i j * z i j ≤ ∑ i, ∑ j, a i j * b i j := by
  let w : ι → ι → ℝ := fun i j => (z i j)^2 - (b i j)^2
  have row : ∑ i, ∑ j, v i * w i j ≤ 0 := by
    apply sum_nonpos
    intro i _
    unfold w
    rw [← mul_sum, sum_sub_distrib, mul_sub]
    exact sub_nonpos.mpr (hw i)
  have col : ∑ i, ∑ j, v j * w i j ≤ 0 := by
    rw [sum_comm]
    have eq : (∑ j, ∑ i, v j * w i j) = ∑ j, ∑ i, v j * w j i := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      unfold w
      rw [hz i j,hb i j]
    exact eq.le.trans row
  have bound : ∑ i, ∑ j, 2*a i j*(z i j-b i j) ≤
      ∑ i, ∑ j, (v i*w i j+v j*w i j) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [← add_mul]
    exact supporting _ _ _ _ _ (hv i) (hv j) (h i j)
  simp only [sum_add_distrib] at bound
  have tiny := bound.trans (add_nonpos row col)
  simp only [mul_assoc, mul_sub, sum_sub_distrib, ← mul_sum] at tiny
  linarith only [tiny]

/-- Total weight of two-step paths ending in a set, expressed as squares.
The hypotheses identify the intermediate row sums and their total. -/
theorem path_mass (z : ι → ℝ) (c : ℝ) (h : ∑ i, z i = ∑ _i : ι, c) :
    (∑ _i : ι, c^2) ≤ ∑ i, (z i)^2 := by
  have s := sum_nonneg (s := (univ : Finset ι))
    (fun i _ => sq_nonneg (z i-c))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h] at s
  simp only [sum_const, card_univ, nsmul_eq_mul] at s ⊢
  nlinarith only [s]

omit [Fintype ι] in
/-- Localize a small internal sum to one of the eligible neighborhoods. -/
theorem neighbors (s : Finset ι) (f : ι → ℝ) (u : ℝ)
    (hne : s.Nonempty) (h : ∑ i ∈ s, f i ≤ (s.card:ℝ)*u) :
    ∃ i ∈ s, f i ≤ u := by
  by_contra! hn
  have g := sum_lt_sum_of_nonempty hne hn
  simp only [sum_const, nsmul_eq_mul] at g
  exact (not_lt.mpr h) g

/-- The middle-index variance is unaffected by the endpoint terms
when their coefficient supports are disjoint. -/
theorem path_variance (a b : ι → ℝ) (h : ∀ i, a i * b i = 0) :
    (∑ i, (a i)^2) ≤ ∑ i, (a i-b i)^2 := by
  apply sum_le_sum
  intro i _
  nlinarith only [h i,sq_nonneg (b i)]

/-- In a box of side L a linear functional is bounded by the sum
of its positive coefficients times L. -/
theorem slope (x g : ι → ℝ) (L : ℝ) (hx : ∀ i, 0 ≤ x i) (hL : ∀ i, x i ≤ L) :
    (∑ i, g i * x i) ≤ L * ∑ i, max (g i) 0 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm L]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx i)).trans
    (mul_le_mul_of_nonneg_left (hL i) (le_max_right _ _))

/-- Ratios when restoring the gaps between sorted coordinates. -/
theorem compression (x y a b C t : ℝ) (hy : 0 < y) (hb : 0 < b)
    (ha : 0 ≤ a)
    (num : x ≤ C * a) (den : C*b ≤ t*y) : x/y ≤ t*(a/b) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hy hb]
  calc
    _ ≤ C*a*b := mul_le_mul_of_nonneg_right num hb.le
    _ = a*(C*b) := by ring
    _ ≤ a*(t*y) := mul_le_mul_of_nonneg_left den ha
    _ = _ := by ring

/-- Projected and rounded ascent in one coordinate, before summation. -/
theorem regret_step (x y z g d r L S : ℝ) (hS : 0 < S)
    (hp : (z-y)^2 ≤ (x+S*d-y)^2) (hd : d^2 ≤ 1)
    (hr : (g-d)*(y-x) ≤ r*L) :
    2*S*(g*(y-x)) ≤ (x-y)^2-(z-y)^2+S^2+2*S*r*L := by
  nlinarith only [hp,mul_le_mul_of_nonneg_left hd (sq_nonneg S),
    mul_le_mul_of_nonneg_left hr hS.le]

/-- A telescoping numerical bound which can be used after summing coordinates. -/
theorem regret_total (cost distance : ℕ → ℝ) (T : ℕ) (C : ℝ)
    (hne : 0 ≤ distance T)
    (h : ∀ k < T, cost k ≤ distance k - distance (k+1) + C) :
    ∑ k ∈ range T, cost k ≤ distance 0 + (T:ℝ)*C := by
  calc
    _ ≤ ∑ k ∈ range T, (distance k - distance (k+1) + C) :=
      sum_le_sum fun k hk => h k (mem_range.mp hk)
    _ = distance 0 - distance T + (T:ℝ)*C := by
        rw [sum_add_distrib, sum_range_sub', sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by linarith

end CriticalFrames.Dispersion
end

#print axioms CriticalFrames.Dispersion.field_drift
#print axioms CriticalFrames.Dispersion.drift_sum
#print axioms CriticalFrames.Dispersion.projection_drift
#print axioms CriticalFrames.Dispersion.supporting
#print axioms CriticalFrames.Dispersion.row_maximum
#print axioms CriticalFrames.Dispersion.path_mass
#print axioms CriticalFrames.Dispersion.neighbors
#print axioms CriticalFrames.Dispersion.path_variance
#print axioms CriticalFrames.Dispersion.slope
#print axioms CriticalFrames.Dispersion.compression
#print axioms CriticalFrames.Dispersion.regret_step
#print axioms CriticalFrames.Dispersion.regret_total
