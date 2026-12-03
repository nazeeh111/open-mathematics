import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LOCC.BalancedPlanes

structure Factors where
  r₀ : ℝ
  r₁ : ℝ
  r₂ : ℝ

def realizes (δ₀₁ δ₀₂ δ₁₂ : ℝ) (r : Factors) : Prop :=
  0 < r.r₀ ∧ 0 < r.r₁ ∧ 0 < r.r₂ ∧
    r.r₀*r.r₁ = δ₀₁ ∧ r.r₀*r.r₂ = δ₀₂ ∧ r.r₁*r.r₂ = δ₁₂

noncomputable def recovered (δ₀₁ δ₀₂ δ₁₂ : ℝ) : Factors :=
  let a := Real.sqrt (δ₀₁*δ₀₂/δ₁₂)
  ⟨a, δ₀₁/a, δ₀₂/a⟩

/-- Positive pair products have unique positive factors, recovered by a
    square root. These factors may be used as half-angle cotangents. -/
theorem positive_recovery (δ₀₁ δ₀₂ δ₁₂ : ℝ)
    (positive₀₁ : 0 < δ₀₁) (positive₀₂ : 0 < δ₀₂) (positive₁₂ : 0 < δ₁₂) :
    realizes δ₀₁ δ₀₂ δ₁₂ (recovered δ₀₁ δ₀₂ δ₁₂) ∧
      ∀ r, realizes δ₀₁ δ₀₂ δ₁₂ r → r = recovered δ₀₁ δ₀₂ δ₁₂ := by
  let a := Real.sqrt (δ₀₁*δ₀₂/δ₁₂)
  have radicand : 0 < δ₀₁*δ₀₂/δ₁₂ := div_pos (mul_pos positive₀₁ positive₀₂) positive₁₂
  have a_pos : 0 < a := Real.sqrt_pos.2 radicand
  have a_sq : a^2 = δ₀₁*δ₀₂/δ₁₂ := Real.sq_sqrt radicand.le
  constructor
  · change 0 < a ∧ 0 < δ₀₁/a ∧ 0 < δ₀₂/a ∧
      a*(δ₀₁/a) = δ₀₁ ∧ a*(δ₀₂/a) = δ₀₂ ∧ (δ₀₁/a)*(δ₀₂/a) = δ₁₂
    refine ⟨a_pos, div_pos positive₀₁ a_pos, div_pos positive₀₂ a_pos, ?_, ?_, ?_⟩
    · rw [mul_comm a, div_mul_cancel₀ _ a_pos.ne']
    · rw [mul_comm a, div_mul_cancel₀ _ a_pos.ne']
    · rw [div_mul_div_comm, ← pow_two, a_sq]
      field_simp
  · rintro ⟨x,y,z⟩ ⟨x_pos, _, _, xy, xz, yz⟩
    change x*y = δ₀₁ at xy
    change x*z = δ₀₂ at xz
    change y*z = δ₁₂ at yz
    have x_sq : x^2 = δ₀₁*δ₀₂/δ₁₂ := by
      apply (eq_div_iff positive₁₂.ne').2
      rw [← xy, ← xz, ← yz]
      ring
    have diff_product : (x-a)*(x+a) = 0 := by nlinarith only [x_sq, a_sq]
    have same_x : x = a := sub_eq_zero.mp ((mul_eq_zero.mp diff_product).resolve_right
      (add_pos x_pos a_pos).ne')
    have same_y : y = δ₀₁/a := by
      apply (eq_div_iff a_pos.ne').2
      simpa only [← same_x, mul_comm y x] using xy
    have same_z : z = δ₀₂/a := by
      apply (eq_div_iff a_pos.ne').2
      simpa only [← same_x, mul_comm z x] using xz
    change Factors.mk x y z = Factors.mk a (δ₀₁/a) (δ₀₂/a)
    rw [same_x, same_y, same_z]

/-- Negative determinants from all three pairs have a unique positive
    factorization with the indicated sign convention. -/
theorem negative_pair_determinants (d₀₁ d₀₂ d₁₂ : ℝ)
    (negative₀₁ : d₀₁ < 0) (negative₀₂ : d₀₂ < 0) (negative₁₂ : d₁₂ < 0) :
    ∃! r : Factors, realizes (-d₀₁) (-d₀₂) (-d₁₂) r := by
  obtain ⟨solution, unique⟩ := positive_recovery (-d₀₁) (-d₀₂) (-d₁₂)
    (neg_pos.mpr negative₀₁) (neg_pos.mpr negative₀₂) (neg_pos.mpr negative₁₂)
  exact ⟨_, solution, unique⟩

section LinearAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Equality of two linear maps with disjoint displacement images
    forces both to fix the input. -/
theorem equal_images_iff_fixed (R S : E →ₗ[ℝ] E)
    (disjoint_ranges : Disjoint
      (LinearMap.range (R - LinearMap.id)) (LinearMap.range (S - LinearMap.id)))
    (x : E) :
    R x = S x ↔ R x = x ∧ S x = x := by
  constructor
  · intro same
    have displacements : (R - LinearMap.id : E →ₗ[ℝ] E) x = (S - LinearMap.id : E →ₗ[ℝ] E) x := by
      simp [same]
    have first : (R - LinearMap.id : E →ₗ[ℝ] E) x = 0 := by
      apply Submodule.disjoint_def.mp disjoint_ranges
      · exact ⟨x,rfl⟩
      · exact ⟨x,displacements.symm⟩
    have fixed : R x = x := sub_eq_zero.mp (by simpa using first)
    exact ⟨fixed, same.symm.trans fixed⟩
  · rintro ⟨first,second⟩
    exact first.trans second.symm

/-- The equal-output kernel is the intersection of the two fixed
    subspaces under disjointness of their displacement ranges. -/
theorem difference_kernel (R S : E →ₗ[ℝ] E)
    (disjoint_ranges : Disjoint
      (LinearMap.range (R - LinearMap.id)) (LinearMap.range (S - LinearMap.id))) :
    LinearMap.ker (R - S) =
      LinearMap.ker (R - LinearMap.id) ⊓ LinearMap.ker (S - LinearMap.id) := by
  ext x
  simpa only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero] using equal_images_iff_fixed R S disjoint_ranges x

end LinearAlgebra

section Triad

structure VectorThree where
  first : ℝ
  second : ℝ
  third : ℝ

def dot (u v : VectorThree) : ℝ :=
  u.first*v.first + u.second*v.second + u.third*v.third

noncomputable def v₁ (x y : ℝ) : VectorThree := ⟨0, -y, x⟩
noncomputable def v₂ (x z : ℝ) : VectorThree := ⟨z, 0, -1/x⟩
noncomputable def v₃ (y z : ℝ) : VectorThree := ⟨-1/z, 1/y, 0⟩

/-- Each prescribed triad vector is perpendicular to its own coordinate
    axis. Its dot product with each other triad vector is minus one. -/
theorem triad_dots (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    dot (v₁ x y) ⟨1,0,0⟩ = 0 ∧
    dot (v₂ x z) ⟨0,1,0⟩ = 0 ∧
    dot (v₃ y z) ⟨0,0,1⟩ = 0 ∧
    dot (v₁ x y) (v₂ x z) = -1 ∧
    dot (v₁ x y) (v₃ y z) = -1 ∧
    dot (v₂ x z) (v₃ y z) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dot, v₁]
  · simp [dot, v₂]
  · simp [dot, v₃]
  · simp [dot, v₁, v₂]
    field_simp
  · simp [dot, v₁, v₃]
    field_simp
  · simp [dot, v₂, v₃]
    field_simp

/-- The Euclidean dot product after adjoining leading coordinate one. -/
def liftedDot (u v : VectorThree) : ℝ := 1 + dot u v

theorem lifted_triad_orthogonal (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    liftedDot (v₁ x y) (v₂ x z) = 0 ∧
    liftedDot (v₁ x y) (v₃ y z) = 0 ∧
    liftedDot (v₂ x z) (v₃ y z) = 0 := by
  obtain ⟨_, _, _, pair₁₂, pair₁₃, pair₂₃⟩ := triad_dots x y z hx hy hz
  simp [liftedDot, pair₁₂, pair₁₃, pair₂₃]

end Triad

section Rationalization

def rationalMass (c τ : ℚ) : ℚ := (c-τ^2)/(2*τ)
def rationalDenominator (c τ : ℚ) : ℚ := (c+τ^2)/(2*τ)

theorem rationalized_difference (c τ : ℚ) (hτ : τ ≠ 0) :
    rationalDenominator c τ - rationalMass c τ = τ := by
  unfold rationalDenominator rationalMass
  field_simp
  ring

theorem rationalized_sum (c τ : ℚ) (hτ : τ ≠ 0) :
    rationalDenominator c τ + rationalMass c τ = c/τ := by
  unfold rationalDenominator rationalMass
  field_simp
  ring

theorem rationalized_factorization (c τ : ℚ) (hτ : τ ≠ 0) :
    (rationalDenominator c τ - rationalMass c τ) *
      (rationalDenominator c τ + rationalMass c τ) = c := by
  rw [rationalized_difference c τ hτ, rationalized_sum c τ hτ,
    mul_comm τ, div_mul_cancel₀ _ hτ]

theorem rationalized_denominator_positive (c τ : ℚ) (hc : 0 < c) (hτ : 0 < τ) :
    0 < rationalDenominator c τ :=
  div_pos (add_pos_of_pos_of_nonneg hc (sq_nonneg τ)) (mul_pos (by norm_num) hτ)

/-- Every positive rational denominator with d²−m²=c>0 comes from
    the chart, with the uniquely recovered parameter τ=d−m. -/
theorem rationalization_converse (c d m : ℚ) (hc : 0 < c) (hd : 0 < d)
    (square : d^2-m^2 = c) :
    0 < d-m ∧ rationalMass c (d-m) = m ∧ rationalDenominator c (d-m) = d := by
  have factor : (d-m)*(d+m) = c := by nlinarith only [square]
  have parameter : 0 < d-m := by
    apply lt_of_not_ge
    intro nonpositive
    have nonnegative : 0 ≤ d+m := by linarith
    have product := mul_nonpos_of_nonpos_of_nonneg nonpositive nonnegative
    rw [factor] at product
    exact (not_lt_of_ge product) hc
  have denominator : 2*(d-m) ≠ 0 := mul_ne_zero (by norm_num) parameter.ne'
  refine ⟨parameter, ?_, ?_⟩
  · unfold rationalMass
    apply (div_eq_iff denominator).2
    nlinarith only [square]
  · unfold rationalDenominator
    apply (div_eq_iff denominator).2
    nlinarith only [square]

end Rationalization

/-- A commuting self-adjoint and skew-adjoint pair has no mixed term in
    its squared star norm. This applies to the scalar and Clifford parts
    before dividing by their rational normalization. -/
theorem skew_sum_star_product {A : Type*} [Ring A] [StarRing A] (M K : A)
    (self_adjoint : star M = M) (skew_adjoint : star K = -K)
    (commuting : K*M = M*K) :
    star (M+K)*(M+K) = M*M - K*K := by
  rw [star_add, self_adjoint, skew_adjoint]
  simp only [add_mul, mul_add, neg_mul, commuting, sub_eq_add_neg]
  abel

#print axioms positive_recovery
#print axioms negative_pair_determinants
#print axioms equal_images_iff_fixed
#print axioms difference_kernel
#print axioms triad_dots
#print axioms lifted_triad_orthogonal
#print axioms rationalized_difference
#print axioms rationalized_sum
#print axioms rationalized_factorization
#print axioms rationalized_denominator_positive
#print axioms rationalization_converse
#print axioms skew_sum_star_product

end LOCC.BalancedPlanes
