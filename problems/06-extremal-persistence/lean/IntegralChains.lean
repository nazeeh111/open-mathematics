import Certificate

namespace ExtremalPersistence.IntegralChains

structure Column where
  positive : Nat
  negative : Nat

abbrev Basis := List (Nat × Column)

/-- An exact signed column. Cancel opposite signs and fail if any
coefficient would leave the set {-1, 0, 1}. -/
def addColumns (a b : Column) : Option Column :=
  if ((a.positive &&& b.positive) ||| (a.negative &&& b.negative)) != 0 then none
  else
    let p := a.positive ||| b.positive
    let q := a.negative ||| b.negative
    let cancel := p &&& q
    some ⟨p ^^^ cancel, q ^^^ cancel⟩

def flipped (c : Column) : Column := ⟨c.negative, c.positive⟩

/-- Use the existing unit pivot if a column has a nonzero coefficient there.
Stored pivots have coefficient +1 and vanish in all earlier pivot coordinates. -/
def reduceAt (c : Column) (entry : Nat × Column) : Option Column :=
  let (i, pivot) := entry
  if c.positive.testBit i then addColumns c (flipped pivot)
  else if c.negative.testBit i then addColumns c pivot
  else some c

def firstBit : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, bits =>
    if bits.testBit 0 then 0 else 1 + firstBit fuel (bits >>> 1)

def insertColumn (width : Nat) (basis : Basis) (column : Column) : Option Basis := do
  let remainder ← basis.foldlM reduceAt column
  let support := remainder.positive ||| remainder.negative
  if support == 0 then return basis
  let lead := firstBit width support
  let pivot := if remainder.positive.testBit lead then remainder else flipped remainder
  return basis ++ [(lead, pivot)]

def edgeIndex (u v : Nat) : Nat :=
  let hi := max u v
  hi * (hi - 1) / 2 + min u v

def triangle (x y z : Nat) : Column :=
  ⟨(1 <<< edgeIndex x y) ||| (1 <<< edgeIndex y z), 1 <<< edgeIndex x z⟩

structure State where
  present : Nat := 0
  edgeCount : Nat := 0
  boundaryOne : Basis := []
  boundaryTwo : Basis := []

def insertEdge (n : Nat) (state : State) (e : Edge) : Option State := do
  let (u, v) := e
  let boundaryOne ← insertColumn n state.boundaryOne ⟨1 <<< v, 1 <<< u⟩
  let boundaryTwo ← (vertices n).foldlM (fun basis w =>
    if w != u && w != v &&
        state.present.testBit (edgeIndex u w) &&
        state.present.testBit (edgeIndex v w) then
      let x := min u w
      let z := max v w
      let y := if w < u then u else min v w
      insertColumn (n * (n - 1) / 2) basis (triangle x y z)
    else some basis) state.boundaryTwo
  return {
    present := state.present ||| (1 <<< edgeIndex u v)
    edgeCount := state.edgeCount + 1
    boundaryOne
    boundaryTwo }

def bettiFromRanks (state : State) : Nat :=
  state.edgeCount - state.boundaryOne.length - state.boundaryTwo.length

def signedTraceFrom (n : Nat) (state : State) : List Edge → Option (List Nat)
  | [] => some [bettiFromRanks state]
  | e :: rest => do
    let next ← insertEdge n state e
    let suffix ← signedTraceFrom n next rest
    return bettiFromRanks state :: suffix

def signedTrace (n : Nat) (order : List Edge) : Option (List Nat) :=
  signedTraceFrom n {} order

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem witness_signed_trace : signedTrace 12 witness = some (trace 5 7 witness) := by
  decide

theorem balanced_signed_trace : signedTrace 12 balanced = some (trace 6 6 balanced) := by
  decide

theorem signed_gap :
    (signedTrace 12 balanced).map List.sum = some 519 ∧
    (signedTrace 12 witness).map List.sum = some 520 := by
  rw [balanced_signed_trace, witness_signed_trace]
  exact ⟨congrArg some balanced_scores, congrArg some witness_scores⟩

theorem signed_balanced_not_globally_dominant :
    ¬ ∀ order : List Edge, (order.length == (complete 12).length &&
      order.eraseDups.length == order.length && order.all ((complete 12).contains ·)) = true →
      ∀ score, (signedTrace 12 order).map List.sum = some score → score ≤ 519 := by
  intro dominance
  exact (by decide : ¬ 520 ≤ 519)
    (dominance witness witness_edge_permutation 520 signed_gap.2)

#print axioms signed_balanced_not_globally_dominant

end ExtremalPersistence.IntegralChains
