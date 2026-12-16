import SlotCross
import Turns

/-! Assembling all three kinds of physical hinges. -/

namespace ThreeRows.Lift
open Transmission

variable {f : Program} {r : Rank} {w : Stack}

theorem Placed.valid (frame : Placed f r w) (ok : FeasibleReading f r) : Valid f w := by
  refine ⟨fun _ _ hx hy eq => frame.injective ok hx hy eq, ?_, ?_⟩
  · intro x y p h
    cases h with
    | piece hs hi he => exact frame.arrow hs hi he
    | cut hs hi ht => exact frame.cut_direction hs hi ht
    | turn hi ht => exact frame.end_direction ok hi ht
  · suffices all : ∀ {a b c d p q}, Hinge f a b p → Hinge f c d q →
        p = q → Apart (w a) (w b) (w c) (w d) by
      exact fun _ _ _ _ _ he hg => (all he hg rfl).1
    intro a b c d p q he hg eq
    cases he with
    | piece hs hi hx =>
      cases hg with
      | piece hz hj hy => exact frame.two_internals hs hz hi hj hx hy eq
      | cut hz hj ht => exact frame.internal_cut hs hz hi hj ht hx eq
      | @turn j t hj ht =>
        obtain ⟨l,u⟩ := pass_bounds f t hj
        exact frame.internal_end hs hi l u ht hx eq _
    | cut hs hi ht =>
      cases hg with
      | piece hz hj hy => exact (frame.internal_cut hz hs hj hi ht hy eq.symm).swap
      | cut hz hj hu => exact frame.two_cuts hs hz hi hj ht hu
      | @turn j u hj hu =>
        obtain ⟨l,v⟩ := pass_bounds f u hj
        exact frame.cut_end hs hi ht l v hu _
    | @turn i t hi ht =>
      obtain ⟨l,u⟩ := pass_bounds f t hi
      cases hg with
      | piece hz hj hy => exact (frame.internal_end hz hj l u ht hy eq.symm _).swap
      | cut hz hj hu => exact (frame.cut_end hz hj hu l u ht _).swap
      | turn hj hu => exact frame.two_turns ok hi hj ht hu

theorem lift_from_checks (checks : PairChecks) (ok : FeasibleReading f r) :
    ∃ w, Valid f w := by
  obtain ⟨cap,bd⟩ := exists_bound f r
  exact ⟨_,(assembled checks ok bd).valid ok⟩

end ThreeRows.Lift
