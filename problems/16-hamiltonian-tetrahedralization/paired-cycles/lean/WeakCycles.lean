import WeakCover5
import WeakCover7
import WeakRouteP
import WeakRouteS
import WeakRouteT

/-! Public statements for ternary words. Rotations and both choices of
the common sign suffice. There is no reflection hypothesis or change to
a zero sign. -/

namespace PairedCycles.Weak

theorem five (w : Word) (p : Packet 5 w) (nz : ¬Flat 5 w) :
    Covered5 w ∧ ∃ tour, check 5 tour = true ∧ Agrees w tour := by
  have f := (cover5 w p).resolve_left nz
  refine ⟨f, ?_⟩
  obtain ⟨i, s, hi, signs⟩ := f
  exact fillP w i s hi signs

theorem seven (w : Word) (p : Packet 7 w) (nz : ¬Flat 7 w) :
    Covered7 w ∧ ∃ tour, check 7 tour = true ∧ Agrees w tour := by
  have f := (cover7 w p).resolve_left nz
  refine ⟨f, ?_⟩
  obtain ⟨i, s, hi, signs⟩ := f
  cases signs with
  | inl leftSigns => exact fillS w i s hi leftSigns
  | inr rightSigns => exact fillT w i s hi rightSigns

theorem five_or_seven {m : Nat} (size : m = 5 ∨ m = 7)
    (w : Word) (p : Packet m w) (nz : ¬ Flat m w) :
    ∃ tour, check m tour = true ∧ Agrees w tour := by
  cases size with
  | inl a => subst m; exact (five w p nz).2
  | inr a => subst m; exact (seven w p nz).2

end PairedCycles.Weak
