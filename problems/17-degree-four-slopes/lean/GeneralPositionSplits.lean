import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
Replay with Lean 4.19.0 and mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run `lake env lean /path/to/GeneralPositionSplits.lean` in a project with
the pinned mathlib and the imported modules built.
-/

set_option autoImplicit false

namespace DegreeFourSlopes.GeneralPositionSplits

variable {F : Type} [Field F]

/-- A vertical spoke, or a spoke whose finite slope belongs to the subfield. -/
def Spoke (S : Subfield F) (dx dy : F) : Prop :=
  dx = 0 ∨ dy / dx ∈ S

private theorem reciprocal_mem (S : Subfield F) (x y : F) (h : Spoke S x y) :
    x / y ∈ S := by
  rcases h with he | hs
  · simpa only [he, zero_div] using S.zero_mem
  · simpa only [inv_div] using S.inv_mem hs

private theorem recover_coordinates (S : Subfield F) (x y : F) (hy : y ≠ 0)
    (h₁ : x / y ∈ S) (h₂ : (x - 1) / y ∈ S) : x ∈ S ∧ y ∈ S := by
  have h := S.sub_mem h₁ h₂
  rw [← sub_div, sub_sub_cancel, one_div] at h
  have hyS : y ∈ S := by simpa only [inv_inv] using S.inv_mem h
  have hxS : x ∈ S := by
    simpa only [div_mul_cancel₀ _ hy] using S.mul_mem h₁ hyS
  exact ⟨hxS, hyS⟩

/-- Recover the center coordinates from the two slopes to A=(0,0) and
B=(1,0) whenever the center lies outside their horizontal line. -/
theorem center_coordinates_mem (S : Subfield F) (x y : F) (hy : y ≠ 0)
    (hA : Spoke S x y) (hB : Spoke S (x - 1) y) :
    x ∈ S ∧ y ∈ S :=
  recover_coordinates S x y hy (reciprocal_mem S x y hA) (reciprocal_mem S (x - 1) y hB)

/-- Recover the coordinates relative to C from the spokes to C and D,
with D one vertical unit above C. -/
theorem offset_coordinates_mem (S : Subfield F) (u v : F) (hu : u ≠ 0)
    (hC : Spoke S u v) (hD : Spoke S u (v - 1)) :
    u ∈ S ∧ v ∈ S := by
  have h := recover_coordinates S v u hu
    (hC.resolve_left hu) (hD.resolve_left hu)
  exact ⟨h.2, h.1⟩

/-- In the normalized shape A=0, B=(1,0), C=(1+t,t), D=C+(0,1), the
four spokes recover t whenever the center is outside at least one base line. -/
theorem parameter_mem (S : Subfield F) (t x y : F)
    (hA : Spoke S x y) (hB : Spoke S (x - 1) y)
    (hC : Spoke S (x - (1 + t)) (y - t))
    (hD : Spoke S (x - (1 + t)) (y - t - 1))
    (hOutside : ¬(y = 0 ∧ x = 1 + t)) : t ∈ S := by
  by_cases hy : y = 0
  · have hu : x - (1 + t) ≠ 0 :=
      fun h => hOutside ⟨hy, sub_eq_zero.mp h⟩
    have hv := (offset_coordinates_mem S _ _ hu hC hD).2
    rw [hy, zero_sub] at hv
    simpa using S.neg_mem hv
  · have ⟨hxS, hyS⟩ := center_coordinates_mem S x y hy hA hB
    by_cases hu : x = 1 + t
    · have h := S.sub_mem hxS S.one_mem
      have he : x - 1 = t := by rw [hu]; ring
      rwa [he] at h
    · have hv := (offset_coordinates_mem S _ _ (sub_ne_zero.mpr hu) hC hD).2
      have h := S.sub_mem hyS hv
      have he : y - (y - t) = t := by ring
      rwa [he] at h

section Ordered

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- In this normalization B=(1,0) is in the open segment from A=(0,0)
to the center (x,y) exactly when it has a parameter of this form. -/
def BBlocks (x y : K) : Prop :=
  ∃ s : K, 0 < s ∧ s < 1 ∧ s * x = 1 ∧ s * y = 0

/-- For t>0, a center lying on both base lines would put B inside the
spoke from A. A proper placement therefore recovers t from its slopes. -/
theorem proper_spokes_force_parameter (S : Subfield K) (t x y : K) (ht : 0 < t)
    (hA : Spoke S x y) (hB : Spoke S (x - 1) y)
    (hC : Spoke S (x - (1 + t)) (y - t))
    (hD : Spoke S (x - (1 + t)) (y - t - 1))
    (hClear : ¬BBlocks x y) : t ∈ S := by
  apply parameter_mem S t x y hA hB hC hD
  rintro ⟨hy, hx⟩
  apply hClear
  have hPos : 0 < 1 + t := add_pos (by simp) ht
  refine ⟨1 / (1 + t), div_pos (by simp) hPos, (div_lt_iff₀ hPos).mpr ?_, ?_, ?_⟩
  · simpa using (lt_add_of_pos_right (1 : K) ht)
  · rw [hx, div_mul_cancel₀ _ hPos.ne']
  · simp [hy]

end Ordered

end DegreeFourSlopes.GeneralPositionSplits

#print axioms DegreeFourSlopes.GeneralPositionSplits.center_coordinates_mem
#print axioms DegreeFourSlopes.GeneralPositionSplits.offset_coordinates_mem
#print axioms DegreeFourSlopes.GeneralPositionSplits.parameter_mem
#print axioms DegreeFourSlopes.GeneralPositionSplits.proper_spokes_force_parameter
