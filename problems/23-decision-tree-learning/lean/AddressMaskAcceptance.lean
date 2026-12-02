import AddressMask

open DecisionTreeLearning.AddressMask

private def addresses : List Nat := [0, 1, 2]
private def seeds : List Nat := [2, 0, 1, 3, 4, 5]
private def decode (seed : Nat) : Nat := seed / 2
private def before (_ : Nat) : Bool := false
private def after (address : Nat) : Bool := address == 1

-- There are two seeds per address, in a different order from the address list.
private theorem balanced :
    List.Perm (seeds.map decode) (repeatedAddresses addresses 2) := by
  change List.Perm [1, 0, 0, 1, 2, 2] [0, 0, 1, 1, 2, 2]
  exact (List.Perm.swap 0 1 [0, 1, 2, 2]).trans
    ((List.Perm.swap 0 1 [1, 2, 2]).cons 0)

example : seeds.countP (fun r => maskedLabel before false (decode r) !=
    maskedLabel after false (decode r)) = 2 := by
  exact encodedMaskedChangeCount seeds decode addresses 2 balanced before after false false

example : seeds.countP (fun r => maskedLabel before false (decode r) !=
    maskedLabel after true (decode r)) = 4 := by
  exact encodedMaskedChangeCount seeds decode addresses 2 balanced before after false true

example (oldOther newOther : Bool) :
    2 ≤ seeds.countP (fun r => maskedLabel before oldOther (decode r) !=
      maskedLabel after newOther (decode r)) := by
  exact encodedMaskedChangeLowerBound seeds decode addresses 2 balanced
    before after oldOther newOther

example (oldOther newOther : Bool) :
    0 < seeds.countP (fun r => maskedLabel before oldOther (decode r) !=
      maskedLabel after newOther (decode r)) := by
  exact cleanAddressForcesChange seeds decode addresses 2 (by decide) balanced
    before after oldOther newOther (by decide) (by decide)

#print axioms DecisionTreeLearning.AddressMask.maskedChange
#print axioms DecisionTreeLearning.AddressMask.maskedChangeCount
#print axioms DecisionTreeLearning.AddressMask.encodedMaskedChangeCount
#print axioms DecisionTreeLearning.AddressMask.encodedMaskedChangeLowerBound
#print axioms DecisionTreeLearning.AddressMask.cleanAddressForcesChange
