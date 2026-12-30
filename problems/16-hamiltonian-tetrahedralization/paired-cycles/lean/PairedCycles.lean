import PairedCyclePacket
import PairedCycle5
import PairedCycle7

/-!
Public statements. The hypotheses refer only to signs of sorted rim quadruples.
The result is the existence of a finite oriented incidence certificate, together
with a rotation at which all the fan signs agree.
-/

namespace PairedCycles

theorem five (w : Word) : UniformFan 5 w ∧
    ∃ tour, check 5 tour = true ∧ Agrees w tour :=
  paired5 w

theorem seven (w : Word) (h : AtMostOne 7 w) : UniformFan 7 w ∧
    ∃ tour, check 7 tour = true ∧ Agrees w tour :=
  paired7 w ((packet_iff 7 w).mpr h)

theorem five_or_seven {m : Nat} (size : m = 5 ∨ m = 7)
    (w : Word) (h : AtMostOne m w) : UniformFan m w ∧
    ∃ tour, check m tour = true ∧ Agrees w tour := by
  cases size with
  | inl a => subst m; exact five w
  | inr a => subst m; exact seven w h

end PairedCycles
