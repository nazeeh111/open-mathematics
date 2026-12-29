import SampleBoards
import SampleOriginal
import SampleBarnes
import SupportSampleGap

/-! Explicit separations from the original sample test. The square also
passes every independent modular area test at the very same split. -/

namespace PalletLoading.Support.Sampling
open Peaks

private def pair (a b : ℕ) (h : Bool) := if h then b else a

private theorem seven {d p L : ℕ} (f : Samples.Support 109 12 7 d p L) :
    d*73+p*108≤15*L ∧ d*73+p*123≤16*L ∧
    d*68+p*116≤15*L ∧ d*68+p*132≤16*L := by
  have a := f 0 15 (by decide)
  have b := f 2 12 (by decide)
  have c := f 5 7 (by decide)
  have e := f 9 0 (by decide)
  omega

theorem Square.original_seven : Couple 109 109 12 7 73 68 := by
  refine ⟨pair 108 123,pair 116 132,⟨by decide,?_⟩,⟨by decide,?_⟩,?_⟩
  · intro h d p L _ f
    cases h
    · exact (seven f).1
    · exact (seven f).2.1
  · intro h d p L _ f
    cases h
    · exact (seven f).2.2.1
    · exact (seven f).2.2.2
  · intro h k _ _
    cases h <;> cases k <;> decide

private theorem twelve {d p L : ℕ} (f : Samples.Support 109 7 12 d p L) :
    d*68+p*42≤9*L ∧ d*68+p*51≤10*L ∧
    d*73+p*39≤9*L ∧ d*73+p*48≤10*L := by
  have a := f 15 0 (by decide)
  have b := f 12 2 (by decide)
  have c := f 7 5 (by decide)
  have e := f 0 9 (by decide)
  omega

theorem Square.original_twelve : Couple 109 109 7 12 68 73 := by
  refine ⟨pair 42 51,pair 39 48,⟨by decide,?_⟩,⟨by decide,?_⟩,?_⟩
  · intro h d p L _ f
    cases h
    · exact (twelve f).1
    · exact (twelve f).2.1
  · intro h d p L _ f
    cases h
    · exact (twelve f).2.2.1
    · exact (twelve f).2.2.2
  · intro h k _ _
    cases h <;> cases k <;> decide

/-- The same split passes both older necessary conditions and fails
the joint tables. The width and height labels in Couple are reversed
when the long side becomes the unit. -/
theorem Square.strict :
    Compatible 109 109 7 12 68 73 ∧
    Couple 109 109 12 7 73 68 ∧ Couple 109 109 7 12 68 73 ∧
    ¬(RealTable 109 109 7 12 68 73 ∧ RealTable 109 109 12 7 73 68) := by
  refine ⟨(Square109.split_iff rfl).mpr ⟨by decide,by decide⟩,Square.original_seven,Square.original_twelve,?_⟩
  rintro ⟨a,b⟩
  exact Square.no_tables rfl ((real_iff (by decide) (by decide)).mp a)
    ((real_iff (by decide) (by decide)).mp b)

theorem Rectangle.original_eleven : Couple 214 116 17 11 28 104 := by
  refine ⟨pair 156 167,pair 32 53,⟨by decide,?_⟩,⟨by decide,?_⟩,?_⟩
  · intro h d p L _ f
    have a := f 0 10 (by decide)
    have b := f 1 9 (by decide)
    have c := f 6 1 (by decide)
    cases h <;> simp [pair,Peaks.size] <;> omega
  · intro h d p L _ f
    have a := f 0 19 (by decide)
    have b := f 10 4 (by decide)
    have c := f 12 0 (by decide)
    cases h <;> simp [pair,Peaks.size] <;> omega
  · intro h k _ _
    cases h <;> cases k <;> decide

theorem Rectangle.original_seventeen : Couple 214 116 11 17 104 28 := by
  refine ⟨pair 14 21,pair 57 70,⟨by decide,?_⟩,⟨by decide,?_⟩,?_⟩
  · intro h d p L _ f
    have a := f 1 6 (by decide)
    have b := f 9 1 (by decide)
    have c := f 10 0 (by decide)
    cases h <;> simp [pair,Peaks.size] <;> omega
  · intro h d p L _ f
    have a := f 0 12 (by decide)
    have b := f 4 10 (by decide)
    have c := f 19 0 (by decide)
    cases h <;> simp [pair,Peaks.size] <;> omega
  · intro h k _ _
    cases h <;> cases k <;> decide

/-- The inconsistency at k=104 is strict even for real heights.
These are just the four relevant entries, with a common row pair. -/
theorem Rectangle.fractional_conflict {x y c e : ℝ}
    (a : 2*104≤x) (b : 3*104≤2*y) (f : x+c≤24*10) (g : y+e≤19*11)
    (r : 8*28≤2*c+3*e) : False := by linarith

variable {W H u v k l : ℕ}

/-- A passing pair of sample tables supplies both older kinds of
necessary conditions with the exact same counts. -/
theorem dominates (hu : 0<u) (hv : 0<v)
    (a : RealTable W H u v k l) (b : RealTable W H v u l k) :
    Compatible W H u v k l ∧ Couple W H v u l k ∧ Couple W H u v k l := by
  have c := all_modular hu hv ((real_iff hu hv).mp a) ((real_iff hv hu).mp b)
  obtain ⟨x,y⟩ := c.caps hu hv
  exact ⟨c,a.original hu x y,b.original hv y x⟩

#print axioms Square.original_seven
#print axioms Square.original_twelve
#print axioms Square.strict
#print axioms Rectangle.original_eleven
#print axioms Rectangle.original_seventeen
#print axioms Rectangle.fractional_conflict
#print axioms dominates
end PalletLoading.Support.Sampling
