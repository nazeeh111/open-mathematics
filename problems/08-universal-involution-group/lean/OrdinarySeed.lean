import MarkedTail
import SeedReduction

namespace UniversalInvolutionGroup.ColourDescent

/-- The 151-row search is untrusted. The selected implications are
    checked as group identities in the original universal group. -/
theorem seed : Seed := by
  open Atom in
    have h := marked_tail (mark 0) (mark 1) (mark 3) (mark 2)
      (fun w ha hb hc hd => marks_cover w ha hb hd hc)
  exact Atom.lift_eq (Atom.nest (Atom.mark 0) (Atom.mark 1) (Atom.mark 2)).symm h

#print axioms seed

end UniversalInvolutionGroup.ColourDescent
