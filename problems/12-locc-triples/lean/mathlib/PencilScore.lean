import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

open scoped InnerProductSpace

namespace LOCC.PencilScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The three pair energies recover the total energy and the three
    individual energies, without orthogonality assumptions. -/
theorem pair_energy_sum (a b c : E) :
    ‖a + b‖^2 + ‖b + c‖^2 + ‖c + a‖^2 =
      ‖a + b + c‖^2 + ‖a‖^2 + ‖b‖^2 + ‖c‖^2 := by
  rw [norm_add_sq_real a b, norm_add_sq_real b c, norm_add_sq_real c a,
      norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left,
      real_inner_comm c a]
  ring

section Plane

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A rotation relation in an oriented plane implies its inverse relation
    as soon as the quarter turn squares to negation on the first vector. -/
theorem inverse_plane_coordinates (quarterTurn : V →ₗ[ℝ] V) (v₁ v₂ : V) (c s : ℝ)
    (square : quarterTurn (quarterTurn v₁) = -v₁) (unit : c*c + s*s = 1)
    (coordinates : v₂ = c • v₁ + s • quarterTurn v₁) :
    v₁ = c • v₂ - s • quarterTurn v₂ := by
  rw [coordinates, map_add, map_smul, map_smul, square]
  simp only [smul_add, smul_smul, smul_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
  calc
    v₁ = (c*c + s*s) • v₁ := by rw [unit, one_smul]
    _ = _ := by
      rw [add_smul, mul_comm s c]
      abel

/-- The common image cancels the cosine terms, leaving the weighted sum
    of the two normal vectors. The maps may in particular be isometries. -/
theorem pair_skew (quarterTurn : V →ₗ[ℝ] V) (r₁ r₂ : V →ₗ[ℝ] W)
    (v₁ v₂ : V) (c s : ℝ)
    (square : quarterTurn (quarterTurn v₁) = -v₁) (unit : c*c + s*s = 1)
    (coordinates : v₂ = c • v₁ + s • quarterTurn v₁)
    (common_image : r₁ v₁ = r₂ v₂) :
    r₁ v₂ - r₂ v₁ = s • (r₁ (quarterTurn v₁) + r₂ (quarterTurn v₂)) := by
  have inverse := inverse_plane_coordinates quarterTurn v₁ v₂ c s square unit coordinates
  have first : r₁ v₂ = c • r₁ v₁ + s • r₁ (quarterTurn v₁) := by
    simpa only [map_add, map_smul] using congrArg r₁ coordinates
  have second : r₂ v₁ = c • r₂ v₂ - s • r₂ (quarterTurn v₂) := by
    simpa only [map_sub, map_smul] using congrArg r₂ inverse
  rw [first, second, common_image, smul_add]
  abel

end Plane

#print axioms pair_energy_sum
#print axioms inverse_plane_coordinates
#print axioms pair_skew

end LOCC.PencilScore
