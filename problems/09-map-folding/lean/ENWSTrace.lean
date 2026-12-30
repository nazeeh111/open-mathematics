import WordWrite

/-! Interval derivation for the physical input 1110101111010.
The selected anchor is 7 and the trial word is CCNRRCNCSRS. -/
namespace Morgan.Packed.Example
open Comb ThreeRows.Bounded.Bits ThreeRows.Rectangles

def input : Word := #[true, true, true, false, true, false, true, true, true, true, false, true, false]
abbrev o := layout (strip input) 7

theorem accepted : Boundary.marked input := by
  refine of_full_interval (k := 7) (by decide) ?_ ?_ ?_
  · intro i hi
    change i+1 < 5 at hi
    have h : ∀ j : Fin 4, vertex input j.val = 1 := by decide
    exact h ⟨i, by omega⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · -- Each line below uses one rule of the interval test.
    have h0 : Free o 0 1 0 :=
      write_leaf (o := o) (i := 0) (s := 0)
        ⟨by decide, by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩
    have h1 : Free o 1 2 0 :=
      write_leaf (o := o) (i := 1) (s := 0)
        ⟨by decide, by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩
    have h2 : Free o 1 3 0 :=
      write_free (o := o) (j := 2) (s := 0)
        ⟨by decide, by decide, by decide⟩ (by decide) ⟨by decide, by decide⟩ h1
    have h3 : Free o 5 6 0 :=
      write_leaf (o := o) (i := 5) (s := 0)
        ⟨by decide, by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩
    have h4 : Free o 7 8 0 :=
      write_leaf (o := o) (i := 7) (s := 0)
        ⟨by decide, by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩
    have h5 : Free o 6 8 1 :=
      write_skip_neg (o := o) (i := 6) (j := 8) (s := 0)
        ⟨by decide, by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) h4
    have h6 : Free o 4 8 1 :=
      write_lower_neg (o := o) (i := 4) (j := 8) (z := 6) (s := 1)
        ⟨by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩ (by decide) h3 h5
    have h7 : Free o 1 8 0 :=
      write_middle_neg (o := o) (i := 1) (j := 8) (z := 3) (t := 1) (s := 0)
        ⟨by decide, by decide, by decide⟩ (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) h2 h6
    have h8 : Free o 1 9 0 :=
      write_free (o := o) (j := 8) (s := 0)
        ⟨by decide, by decide, by decide⟩ (by decide) ⟨by decide, by decide⟩ h7
    have h9 : Free o 0 10 0 :=
      write_lower_pos (o := o) (i := 0) (j := 9) (z := 1) (s := 0)
        ⟨by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩ h0 h8
    have h10 : Free o 0 11 0 :=
      write_skip_left (o := o) (j := 10)
        ⟨by decide, by decide, by decide⟩ (by decide) (by decide) h9
    exact h10

theorem folds : atHeight 2 input := sound input accepted

#print axioms accepted
#print axioms folds
end Morgan.Packed.Example
