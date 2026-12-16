import FrameBoundary
import FrameMoves
import FrameChecks
import Projection
import EncodeBackward
import Construct
import SlotPairs

/-!
The arbitrary-size theorem in pass, slot and cell coordinates.
Both finite verification suites are discharged here.
-/

namespace ThreeRows
open Lift Transmission Frames Encoding Stamps

theorem Frames.atlas {f : Program} {w : Stack} (ok : Valid f w) :
    Atlas f (reading f w) := by
  constructor
  · intro s i hs hi; exact single_view verified ok hs hi
  · intro s i j k _ hs hi hj hk d e g
    exact triple_view verified ok (by omega) hi hj hk d e g
  · intro i hi; exact anchors verified ok hi
  · intro s i j hs hi hj d; exact to_right verified ok hs hi hj d
  · intro s i j lo hs hi hj d; exact to_left verified ok lo hs hi hj d
  · intro k i j hk hi hj a b; exact test_view verified ok hk hi hj a b

theorem map_compiler (f : Transmission.Program) :
    (∃ r, FeasibleReading f r) ↔ ∃ w, Lift.Valid f w := by
  constructor
  · rintro ⟨r,h⟩
    exact lift_from_checks checked_pairs h
  · rintro ⟨w,h⟩
    exact ⟨_,project_order (Frames.atlas h) (Frames.boundary h)⟩

theorem grid_reduction {t l} (φ : Stamps.Formula t l) :
    Stamps.Satisfiable φ ↔ ∃ w, Lift.Valid (Encoding.program φ) w :=
  (program_equivalence φ).trans (map_compiler _)

end ThreeRows
