import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace LOCC.ImprimitiveTags

abbrev Vector := Fin 3 → ℚ
abbrev Matrix := Fin 3 → Vector

def coords (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

@[simp] private theorem fin01 : (0 : Fin 3) ≠ 1 := by decide
@[simp] private theorem fin02 : (0 : Fin 3) ≠ 2 := by decide
@[simp] private theorem fin10 : (1 : Fin 3) ≠ 0 := by decide
@[simp] private theorem fin12 : (1 : Fin 3) ≠ 2 := by decide
@[simp] private theorem fin20 : (2 : Fin 3) ≠ 0 := by decide
@[simp] private theorem fin21 : (2 : Fin 3) ≠ 1 := by decide

def x₀ : Vector := coords 1 2 0
def y₀ : Vector := coords (-2) 1 0

def B : Matrix := coords
  (coords (-7/25) (24/25) 0) (coords (-24/25) (-7/25) 0) (coords 0 0 1)

def C : Matrix := coords
  (coords (7/9) (-4/9) (4/9)) (coords (4/9) (-1/9) (-8/9)) (coords (4/9) (8/9) (1/9))

def D : Matrix := coords
  (coords (-1/9) (-4/9) (8/9)) (coords (-4/9) (-7/9) (-4/9)) (coords (8/9) (-4/9) (-1/9))

def dot (x y : Vector) : ℚ := x 0*y 0 + x 1*y 1 + x 2*y 2

def applyRotation (m : Matrix) (x : Vector) : Vector := fun i => dot (m i) x

def determinant (m : Matrix) : ℚ :=
  m 0 0 * (m 1 1*m 2 2 - m 1 2*m 2 1) -
    m 0 1 * (m 1 0*m 2 2 - m 1 2*m 2 0) +
    m 0 2 * (m 1 0*m 2 1 - m 1 1*m 2 0)

theorem proper_rotations :
    ∀ i j : Fin 3,
      dot (B i) (B j) = (if i = j then 1 else 0) ∧
      dot (C i) (C j) = (if i = j then 1 else 0) ∧
      dot (D i) (D j) = (if i = j then 1 else 0) := by
  intro i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> subst i <;> subst j <;>
    norm_num [dot, B, C, D, coords]

theorem determinants_one : determinant B = 1 ∧ determinant C = 1 ∧ determinant D = 1 := by
  norm_num [determinant, B, C, D, coords]

def firstTags : Matrix := coords x₀ (applyRotation B x₀) (applyRotation C y₀)
def secondTags : Matrix := coords y₀ (applyRotation B y₀) (applyRotation D x₀)
def firstWeights : Vector := coords (3/8) (25/104) (5/13)
def secondWeights : Vector := coords (1/8) (25/56) (3/7)

def weightedCoordinate (w : Vector) (tags : Matrix) (j : Fin 3) : ℚ :=
  w 0 * tags 0 j + w 1 * tags 1 j + w 2 * tags 2 j

theorem weight_normalization :
    firstWeights 0 + firstWeights 1 + firstWeights 2 = 1 ∧
    secondWeights 0 + secondWeights 1 + secondWeights 2 = 1 := by
  norm_num [firstWeights, secondWeights, coords]

theorem weights_positive : ∀ i : Fin 3, 0 < firstWeights i ∧ 0 < secondWeights i := by
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with h | h | h <;> subst i <;> norm_num [firstWeights, secondWeights, coords]

theorem equatorial_and_squared_norm :
    ∀ i : Fin 3, firstTags i 2 = 0 ∧ secondTags i 2 = 0 ∧
      dot (firstTags i) (firstTags i) = 5 ∧ dot (secondTags i) (secondTags i) = 5 := by
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with h | h | h <;> subst i <;> norm_num [firstTags, secondTags, applyRotation, dot, x₀, y₀, B, C, D, coords]

theorem both_weighted_centroids_zero : ∀ j : Fin 3,
    weightedCoordinate firstWeights firstTags j = 0 ∧
      weightedCoordinate secondWeights secondTags j = 0 := by
  intro j
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with h | h | h <;> subst j <;> norm_num [weightedCoordinate, firstWeights, secondWeights, firstTags, secondTags,
      applyRotation, dot, x₀, y₀, B, C, D, coords]

/-- Under a linear Bloch encoding, weights summing to one and a zero
    centroid yield complete effects of the form p * (I - Bloch(v)).
    The common normalization of the Bloch vectors is immaterial here. -/
theorem complementary_effects_sum {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    (bloch : V →ₗ[ℝ] E) (identity : E) (u v w : V) (p q r : ℝ)
    (total : p + q + r = 1) (centroid : p • u + q • v + r • w = 0) :
    p • (identity - bloch u) + q • (identity - bloch v) +
        r • (identity - bloch w) = identity := by
  calc
    _ = (p + q + r) • identity - bloch (p • u + q • v + r • w) := by
      simp only [smul_sub, add_smul, map_add, LinearMap.map_smul]
      abel
    _ = identity := by rw [total, centroid, one_smul, map_zero, sub_zero]

/-- The same complementary effect kills a tag in the +1 eigenspace
    of its Bloch operator. -/
theorem complementary_effect_annihilates {V : Type*} [AddCommGroup V] [Module ℝ V]
    (pauli : V →ₗ[ℝ] V) (tag : V) (p : ℝ) (aligned : pauli tag = tag) :
    (p • ((LinearMap.id : V →ₗ[ℝ] V) - pauli)) tag = 0 := by
  simp [aligned]

#print axioms proper_rotations
#print axioms determinants_one
#print axioms weight_normalization
#print axioms weights_positive
#print axioms equatorial_and_squared_norm
#print axioms both_weighted_centroids_zero
#print axioms complementary_effects_sum
#print axioms complementary_effect_annihilates

end LOCC.ImprimitiveTags
