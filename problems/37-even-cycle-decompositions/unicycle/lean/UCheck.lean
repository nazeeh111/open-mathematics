import Travel

/-! Public statements and axiom audit. -/
namespace Branches

example (start : Pair) (rest : List Pair)
    (f : Unsplit start) (b : Initial start) (m : Mark start = true)
    (h : ∀ r ∈ rest, Unsplit r) (g : ∀ r ∈ rest, Initial r)
    (e : Len rest = false) (q : Total rest = true) :
    ∃ i, Walk (start :: rest) i i :=
  pairedShore start rest f b m h g e q

example (start : Pair) (rest : List Pair)
    (f : ¬ Unsplit start) (h : ∀ r ∈ rest, Unsplit r)
    (m : ∃ r ∈ rest, Initial r ∧ Mark r = true) :
    ∃ i, Walk (start :: rest) i i :=
  oddShore start rest f h m

end Branches

#print axioms Branches.tree
#print axioms Branches.atPort
#print axioms Branches.firstBit
#print axioms Branches.twoPorts
#print axioms Branches.charge
#print axioms Branches.closeEqual
#print axioms Branches.closeSplit
#print axioms Branches.markEq
#print axioms Branches.markedHead
#print axioms Branches.noMove
#print axioms Branches.arc
#print axioms Branches.around
#print axioms Branches.tally
#print axioms Branches.pairedShore
#print axioms Branches.oddShore
