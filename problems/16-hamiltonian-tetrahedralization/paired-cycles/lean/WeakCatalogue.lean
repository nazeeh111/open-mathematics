import WeakCycles
import WeakLower

/-! The upper and lower comparisons concern only signed rotations of S and T.
The upper proof starts with the packet law. The lower proof tests actual strict
integer data. No geometric implication between these hypotheses is assumed. -/
namespace PairedCycles.Weak.Examples

/-- Keep all S rotations and one prescribed sign of T at each site. -/
def standard (e : Bool) : Catalogue where
  useS := fun _ _ => true
  useT := fun _ s => s == e

def Selects (c : Catalogue) (w : Word) : Prop :=
  ∃ i b, i < 7 ∧ ((c.useS i b = true ∧ S w i b) ∨ (c.useT i b = true ∧ T w i b))

theorem selectedCycle {c : Catalogue} {w : Word} (picked : Selects c w) :
    Solution 7 w := by
  obtain ⟨i, b, small, found⟩ := picked
  cases found with
  | inl h => exact fillS w i b small h.2
  | inr h => exact fillT w i b small h.2

/-- The chosen 21 patterns cover all nonflat ternary packet words. -/
theorem standardCover (e : Bool) : cost (standard e) = 21 ∧
    ∀ w : Word, Packet 7 w → ¬Flat 7 w → Selects (standard e) w := by
  constructor
  · cases e <;> decide +kernel
  intro w p nz
  obtain ⟨i,b,small,hit⟩ := fixed7 w p nz e
  cases hit with
  | inl h => exact ⟨i,b,small, Or.inl ⟨rfl,h⟩⟩
  | inr h =>
    have chosen : (standard e).useT i e = true := by cases e <;> rfl
    exact ⟨i,e,small, Or.inr ⟨chosen,h⟩⟩

example (e : Bool) (w : Word) (p : Packet 7 w) (nz : ¬Flat 7 w) :
    Solution 7 w :=
  selectedCycle ((standardCover e).2 w p nz)

end PairedCycles.Weak.Examples

#print axioms PairedCycles.Weak.Examples.twentyOne
#print axioms PairedCycles.Weak.Examples.selectedCycle
#print axioms PairedCycles.Weak.Examples.standardCover
