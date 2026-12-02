import Lean

namespace DecisionTreeLearning.AddressMask

variable {Address Seed : Type}

/-- One term is the selected data bit. The other term is the XOR of
the base label and the second addressed data bit on the fixed slice. -/
def maskedLabel (data : Address → Bool) (other : Bool) (a : Address) : Bool :=
  Bool.xor (data a) other

/-- For a clean address, the change is the data change on that address or
its complement, depending only on the change of the other term. -/
theorem maskedChange (before after : Address → Bool) (oldOther newOther : Bool)
    (a : Address) :
    (maskedLabel before oldOther a != maskedLabel after newOther a) =
      if oldOther != newOther then Bool.not (before a != after a) else before a != after a := by
  cases hb : before a <;> cases ha : after a <;>
    cases oldOther <;> cases newOther <;> simp [maskedLabel, hb, ha]

/-- Exact disagreement count on any finite list of clean addresses. -/
theorem maskedChangeCount (addresses : List Address) (before after : Address → Bool)
    (oldOther newOther : Bool) :
    addresses.countP (fun a => maskedLabel before oldOther a != maskedLabel after newOther a) =
      if oldOther != newOther then
        addresses.length - addresses.countP (fun a => before a != after a)
      else addresses.countP (fun a => before a != after a) := by
  have predicates : (fun a => maskedLabel before oldOther a != maskedLabel after newOther a) =
      fun a => if oldOther != newOther then Bool.not (before a != after a) else before a != after a := by
    funext a
    exact maskedChange before after oldOther newOther a
  rw [predicates]
  by_cases changed : (oldOther != newOther) = true
  · simp only [if_pos changed]
    have partition := List.length_eq_countP_add_countP
      (fun a => before a != after a) (l := addresses)
    have complement :
        (fun a => Bool.not (before a != after a)) = (fun a => decide (¬(before a != after a))) := by
      funext a
      cases before a <;> cases after a <;> rfl
    rw [complement]
    omega
  · simp only [if_neg changed]

/-- Repeat each address once per member of its equal-size encoding fiber. -/
def repeatedAddresses (addresses : List Address) (fiberSize : Nat) : List Address :=
  addresses.flatMap (fun a => List.replicate fiberSize a)

private theorem repeatedCount (addresses : List Address) (fiberSize : Nat)
    (p : Address → Bool) :
    (repeatedAddresses addresses fiberSize).countP p = fiberSize * addresses.countP p := by
  induction addresses with
  | nil => simp [repeatedAddresses]
  | cons a addresses ih =>
    simp only [repeatedAddresses, List.flatMap_cons, List.countP_append] at ih ⊢
    rw [ih, List.countP_replicate, List.countP_cons, Nat.mul_add]
    cases h : p a <;> simp [h, Nat.add_comm]

/-- An encoded seed sample with constant fiber size has the same address
count after dividing out that common multiplicity. Any ordering of the
decoded sample is allowed. -/
theorem encodedMaskedChangeCount (seeds : List Seed) (decode : Seed → Address)
    (addresses : List Address) (fiberSize : Nat)
    (balanced : List.Perm (seeds.map decode) (repeatedAddresses addresses fiberSize))
    (before after : Address → Bool) (oldOther newOther : Bool) :
    seeds.countP (fun r => maskedLabel before oldOther (decode r) !=
      maskedLabel after newOther (decode r)) =
      fiberSize * (if oldOther != newOther then
        addresses.length - addresses.countP (fun a => before a != after a)
      else addresses.countP (fun a => before a != after a)) := by
  have permCount := balanced.countP_eq
    (fun a => maskedLabel before oldOther a != maskedLabel after newOther a)
  rw [List.countP_map] at permCount
  rw [repeatedCount, maskedChangeCount] at permCount
  exact permCount

/-- Under either change of the other term, at least the smaller side of
the changed-address partition contributes disagreements. -/
theorem encodedMaskedChangeLowerBound (seeds : List Seed) (decode : Seed → Address)
    (addresses : List Address) (fiberSize : Nat)
    (balanced : List.Perm (seeds.map decode) (repeatedAddresses addresses fiberSize))
    (before after : Address → Bool) (oldOther newOther : Bool) :
    let changed := addresses.countP (fun a => before a != after a)
    fiberSize * min changed (addresses.length - changed) ≤
      seeds.countP (fun r => maskedLabel before oldOther (decode r) !=
        maskedLabel after newOther (decode r)) := by
  dsimp only
  rw [encodedMaskedChangeCount seeds decode addresses fiberSize balanced]
  apply Nat.mul_le_mul_left
  split
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_left _ _

/-- A nonempty proper set of changed data addresses forces a disagreement
on any clean slice whose encoding has positive equal-size fibers. -/
theorem cleanAddressForcesChange (seeds : List Seed) (decode : Seed → Address)
    (addresses : List Address) (fiberSize : Nat) (positiveFiber : 0 < fiberSize)
    (balanced : List.Perm (seeds.map decode) (repeatedAddresses addresses fiberSize))
    (before after : Address → Bool) (oldOther newOther : Bool)
    (someChanged : 0 < addresses.countP (fun a => before a != after a))
    (someUnchanged : addresses.countP (fun a => before a != after a) < addresses.length) :
    0 < seeds.countP (fun r => maskedLabel before oldOther (decode r) !=
      maskedLabel after newOther (decode r)) := by
  rw [encodedMaskedChangeCount seeds decode addresses fiberSize balanced]
  apply Nat.mul_pos positiveFiber
  split
  · omega
  · exact someChanged

end DecisionTreeLearning.AddressMask
