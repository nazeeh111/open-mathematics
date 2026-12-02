import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LOCC.GramCertificate

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Closure under every nonnegative unit-sum combination of two points. -/
def ConvexDomain (S : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a • x + b • y ∈ S

/-- Concavity on a domain, expressed by its two-point inequality. -/
def ConcaveOnDomain (S : Set E) (f : E → ℝ) : Prop :=
  ConvexDomain S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a • f x + b • f y ≤ f (a • x + b • y)

/-- The concave functional evaluated at the equal-weight barycenter of
    the origin and three certificate vertices is at least 3/16. -/
theorem barycenter_lower_bound (domain : Set E) (f : E → ℝ)
    (concave : ConcaveOnDomain domain f)
    (x y z : E) (h0 : 0 ∈ domain) (hx : x ∈ domain)
    (hy : y ∈ domain) (hz : z ∈ domain)
    (zero_bound : 0 ≤ f 0) (x_bound : 1/4 ≤ f x)
    (y_bound : 1/4 ≤ f y) (z_bound : 1/4 ≤ f z) :
    3/16 ≤ f ((1/4 : ℝ) • (x + y + z)) := by
  let half : ℝ := 1/2
  let left := half • (0 : E) + half • x
  let right := half • y + half • z
  have half_nonnegative : 0 ≤ half := by norm_num [half]
  have total : half + half = 1 := by norm_num [half]
  have left_in := concave.1 h0 hx half_nonnegative half_nonnegative total
  have right_in := concave.1 hy hz half_nonnegative half_nonnegative total
  have first : half • f 0 + half • f x ≤ f left :=
    concave.2 h0 hx half_nonnegative half_nonnegative total
  have second : half • f y + half • f z ≤ f right :=
    concave.2 hy hz half_nonnegative half_nonnegative total
  have third : half • f left + half • f right ≤ f (half • left + half • right) :=
    concave.2 left_in right_in half_nonnegative half_nonnegative total
  have barycenter : half • left + half • right = (1/4 : ℝ) • (x + y + z) := by
    simp only [left, right, smul_zero, zero_add, smul_add, smul_smul]
    have quarter : half * half = (1/4 : ℝ) := by norm_num [half]
    rw [quarter, ← add_assoc]
  rw [barycenter] at third
  simp only [smul_eq_mul, half] at first second third
  linarith

/-- An affine term plus the diagonal of a bilinear form is concave on
    every convex set if the form is nonpositive on its differences.
    No symmetry premise is needed for the diagonal quadratic. -/
theorem concave_of_nonpositive_quadratic (domain : Set E)
    (convex : ConvexDomain domain)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (linear : E →ₗ[ℝ] ℝ) (constant : ℝ)
    (nonpositive : ∀ x ∈ domain, ∀ y ∈ domain, B (x-y) (x-y) ≤ 0) :
    ConcaveOnDomain domain (fun x => constant + linear x + B x x) := by
  refine ⟨convex, ?_⟩
  intro x hx y hy a b ha hb total
  have deficit : 0 ≤ -(a*b)*B (x-y) (x-y) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (mul_nonneg ha hb))
      (nonpositive x hx y hy)
  have coefficient : b = 1-a := by linarith
  subst b
  change a * (constant + linear x + B x x) +
      (1-a) * (constant + linear y + B y y) ≤
    constant + linear (a • x + (1-a) • y) +
      B (a • x + (1-a) • y) (a • x + (1-a) • y)
  have difference :
        constant + linear (a • x + (1-a) • y) +
            B (a • x + (1-a) • y) (a • x + (1-a) • y) -
          (a * (constant + linear x + B x x) + (1-a) * (constant + linear y + B y y)) =
        -(a*(1-a))*B (x-y) (x-y) := by
    simp only [map_add, map_sub, LinearMap.map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [← difference] at deficit
  exact sub_nonneg.mp deficit

#print axioms barycenter_lower_bound
#print axioms concave_of_nonpositive_quadratic

end LOCC.GramCertificate
