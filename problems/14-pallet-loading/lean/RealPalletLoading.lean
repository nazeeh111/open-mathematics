import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import ProfileGap

namespace PalletLoading

/-- Real and integer lower-left coordinates give equivalent packing models. -/
theorem real_packing_iff_integer (L W : Int) {n : Nat}
    (width height : Fin n → Int) :
    (∃ x y, Fits (fun k : Int => (k : ℝ)) (fun u k => u + (k : ℝ))
      L W width height x y) ↔
    (∃ x y, Fits id Int.add L W width height x y) :=
  packing_iff_integer (fun k : Int => (k : ℝ)) (fun u k => u + (k : ℝ))
    Int.floor (fun h => Int.floor_mono h) Int.floor_intCast
    (fun u k => Int.floor_add_intCast u k)
    (fun h => Int.cast_le.mpr h) (fun u k => Int.cast_add u k)
    L W width height

/-- Nine boxes of dimensions 2 by 5 do not fit a 13 by 7 pallet. -/
theorem real_profile_gap_no_nine {w h : Fin 9 → Int} {x y : Fin 9 → ℝ}
    (orient : ∀ i, (w i = 2 ∧ h i = 5) ∨ (w i = 5 ∧ h i = 2))
    (fit : Fits (fun k : Int => (k : ℝ)) (fun u k => u + (k : ℝ)) 13 7 w h x y) :
    False := by
  obtain ⟨_, _, intFit⟩ := (real_packing_iff_integer 13 7 w h).mp ⟨x, y, fit⟩
  exact profile_gap_no_nine orient intFit

#print axioms real_packing_iff_integer
#print axioms real_profile_gap_no_nine

end PalletLoading
