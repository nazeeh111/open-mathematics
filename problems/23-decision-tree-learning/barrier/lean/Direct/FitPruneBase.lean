import Direct.RepeatPrune

/-!
# Relative error and mass on a face

The best constant on a face makes errors on its minority label. Adding
a fixed allowance α to this conditional error gives the weight used in
the influence test. The mass also includes the probability of the face.
-/

open UniformBarrier
noncomputable section
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I : Type} [DecidableEq I] [Fintype I] {F : Face I} {i : I} {α : ℚ}

def minority (f : Input I → Bool) (F : Face I) : ℚ :=
  min (error f F (.leaf false)) (error f F (.leaf true))

def weight (f : Input I → Bool) (α : ℚ) (F : Face I) : ℚ := minority f F + α

def mass (f : Input I → Bool) (α : ℚ) (F : Face I) : ℚ :=
  weight f α F / (2 : ℚ) ^ width F

theorem minority_nonneg (f : Input I → Bool) (F : Face I) : 0 ≤ minority f F :=
  le_min (dist_nonneg _ _) (dist_nonneg _ _)

theorem minority_le (f : Input I → Bool) (F : Face I) (b : Bool) :
    minority f F ≤ error f F (.leaf b) := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem exists_minority (f : Input I → Bool) (F : Face I) :
    ∃ b, error f F (.leaf b) = minority f F := by
  rcases le_total (error f F (.leaf false)) (error f F (.leaf true)) with h | h
  · exact ⟨false, (min_eq_left h).symm⟩
  · exact ⟨true, (min_eq_right h).symm⟩

theorem weight_nonneg (f : Input I → Bool) (ha : 0 ≤ α) (F : Face I) : 0 ≤ weight f α F :=
  add_nonneg (minority_nonneg _ _) ha

theorem mass_blank (f : Input I → Bool) (α : ℚ) :
    mass f α blank = weight f α blank := by
  rw [mass, width_blank, pow_zero, div_one]

theorem error_leaf_split (f : Input I → Bool) (free : F i = none) (c : Bool) :
    error f (pin F i false) (.leaf c) + error f (pin F i true) (.leaf c) =
      2 * error f F (.leaf c) := by
  unfold error
  simp only [rest_pin _ free, dist_split]

/-- On each child, its best constant does at least as well as the
best constant for the parent. -/
theorem minority_pin (f : Input I → Bool) (free : F i = none) :
    minority f (pin F i false) + minority f (pin F i true) ≤ 2 * minority f F := by
  obtain ⟨b, best⟩ := exists_minority f F
  rw [← best, ← error_leaf_split f free b]
  exact add_le_add (minority_le _ _ _) (minority_le _ _ _)

theorem weight_pin (f : Input I → Bool) (α : ℚ) (free : F i = none) :
    weight f α (pin F i false) + weight f α (pin F i true) ≤ 2 * weight f α F := by
  unfold weight
  linarith only [minority_pin f free]

end Direct.Fit
