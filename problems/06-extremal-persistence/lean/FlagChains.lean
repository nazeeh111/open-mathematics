import Certificate

namespace ExtremalPersistence.FlagChains

-- Fixed coordinate positions for edges {u,v} with u < v.
def edgeIndex (u v : Nat) : Nat :=
  let lo := min u v
  let hi := max u v
  hi * (hi - 1) / 2 + lo

def unit (i : Nat) : Nat := 1 <<< i

def edgeCoordinate (u v : Nat) : Nat := unit (edgeIndex u v)

-- Each column is a bit vector, representing a vector over F₂.
-- A stored column vanishes at all pivots preceding its own in the list.
abbrev Echelon := List (Nat × Nat)

def firstSetBit : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, bits =>
    if bits.testBit 0 then 0 else 1 + firstSetBit fuel (bits >>> 1)

def addColumn (width : Nat) (basis : Echelon) (column : Nat) : Echelon :=
  let remainder := basis.foldl (fun c (pivot, vector) =>
    if c.testBit pivot then c ^^^ vector else c) column
  if remainder == 0 then basis else basis ++ [(firstSetBit width remainder, remainder)]

structure State where
  present : Nat := 0
  edgeCount : Nat := 0
  boundaryOne : Echelon := []
  boundaryTwo : Echelon := []

-- The ∂₁ column is the sum of the two endpoint vectors. The new ∂₂
-- columns are precisely the triangles whose third edge has just arrived.
def insertEdge (n : Nat) (state : State) (e : Edge) : State :=
  let (u, v) := e
  let uv := edgeCoordinate u v
  let boundaryTwo := (vertices n).foldl (fun basis w =>
    if w != u && w != v &&
        state.present.testBit (edgeIndex u w) &&
        state.present.testBit (edgeIndex v w) then
      addColumn (n * (n - 1) / 2) basis (uv ||| edgeCoordinate u w ||| edgeCoordinate v w)
    else basis) state.boundaryTwo
  { present := state.present ||| uv
    edgeCount := state.edgeCount + 1
    boundaryOne := addColumn n state.boundaryOne (unit u ||| unit v)
    boundaryTwo }

def chainBetti (state : State) : Nat :=
  state.edgeCount - state.boundaryOne.length - state.boundaryTwo.length

def chainTraceFrom (n : Nat) : State → List Edge → List Nat
  | state, [] => [chainBetti state]
  | state, edge :: rest =>
    chainBetti state :: chainTraceFrom n (insertEdge n state edge) rest

def chainTrace (n : Nat) (order : List Edge) : List Nat :=
  chainTraceFrom n {} order

def isPermutation (n : Nat) (order : List Edge) : Bool :=
  (order.length == (complete n).length) &&
    (order.eraseDups.length == order.length) &&
    order.all ((complete n).contains ·)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem witness_permutation : isPermutation 12 witness = true := by decide

theorem witness_trace : chainTrace 12 witness = trace 5 7 witness := by decide

theorem witness_total : (chainTrace 12 witness).sum = 520 := by
  rw [witness_trace, witness_scores]

theorem balanced_permutation : isPermutation 12 balanced = true := by decide

theorem balanced_trace : chainTrace 12 balanced = trace 6 6 balanced := by decide

theorem balanced_total : (chainTrace 12 balanced).sum = 519 := by
  rw [balanced_trace, balanced_scores]

theorem balanced_schedule_not_globally_optimal :
    ¬ ∀ order, isPermutation 12 order = true →
      (chainTrace 12 order).sum ≤ (chainTrace 12 balanced).sum := by
  intro optimal
  have comparison := optimal witness witness_permutation
  rw [witness_total, balanced_total] at comparison
  omega

#print axioms balanced_schedule_not_globally_optimal

end ExtremalPersistence.FlagChains
