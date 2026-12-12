import Barrier.Extract
import Mathlib.Data.Prod.Lex

/-! Executable test of the raw label and the zero-path search. A row
takes color x₀ XOR x₁. Its canonical zero is the all-zero word. The
only event asks for this color and a true guard. -/

open UniformBarrier

namespace Smoke

abbrev Bit := Fin 1
abbrev Coord := Wire Bit Bit 1

def row : Coord := .inl (0, 0)
def gate : Coord := .inr 0

def game : UniformBarrier.System Bit Bit Bit 1 where
  members _ := {0}
  color _ _ := 0
  aux _ := {0}
  value _ _ := true

def table (w : Input (Block 1)) : Color 1 := if w 0 != w 1 then 1 else 0

def canonical (c : Color 1) (i : Block 1) : Bool := decide (c = 1 ∧ i = 0)

def query (x : Input Coord) : Bool := game.check table canonical 0 x

/-- The inner false edge on the true branch is impossible. -/
def repeated : UniformBarrier.Tree Coord :=
  .ask gate (.leaf false) (.ask gate (.leaf false) (.leaf true))

def inconsistent : UniformBarrier.Tree Coord :=
  .ask gate (.leaf true) (.ask gate (.leaf false) (.leaf true))

def point (r : Nat) : Input Coord
  | .inl (_,i) => r.testBit i.val
  | .inr _ => r.testBit 8

abbrev R := Fin 2
abbrev Event := Fin 3
abbrev S := Slot R 1
abbrev Aux := Layout.Aux Event S 2

local instance : LinearOrder S :=
  LinearOrder.lift' (fun x : S => toLex x) toLex.injective

def members (j : Event) : Finset R :=
  if j = 1 then {0, 1} else if j = 0 then {0} else {1}

def offers (_ : Event) (_ : R) : Color 1 := 0

/-- Slots (0,0) and (1,0) share a cluster. Each unused color has a
singleton cluster, so the only contest is {0,1} versus {1,2}. -/
def cluster (s : S) : Fin 3 :=
  if s.2 = 0 then 0 else if s.1 = 0 then 1 else 2

def overlap := Public.layout members offers cluster 2

def examplePoint (isolated : Event) (side missing : Bool) :
    Input (Wire R Aux 1)
  | .inl (r,i) =>
      decide (i = 0) && missing && ((isolated == 0 && r == 1) || (isolated == 2 && r == 0))
  | .inr (.inl (j,_)) => j == isolated
  | .inr (.inr (s,t)) => if s == (0,0) && t == (1,0) then side else !side

def compare (j : Event) (side missing : Bool) : Bool :=
  overlap.check table canonical 0 (examplePoint j side missing)

end Smoke

open Smoke

def main : IO Unit := do
  for r in [:512] do
    let x := point r
    if query x != decide (r = 256) then
      throw <| IO.userError s!"Unexpected raw answer at {r}"
    if game.check table canonical 1 x != (r.testBit 8 && (r.testBit 0 == r.testBit 1)) then
      throw <| IO.userError s!"Unexpected exception behavior at {r}"
  let hits := game.search table canonical 0 repeated 1
  if hits.length != 1 || hits.any (fun x => x gate) then
    throw <| IO.userError "The genuine zero path was missed"
  if !(game.search table canonical 0 repeated 0).isEmpty then
    throw <| IO.userError "Width-zero search accepted a nonconstant target"
  if !(game.search table canonical 0 inconsistent 1).isEmpty then
    throw <| IO.userError "Search trusted an unreachable leaf"
  if game.clean table canonical 0 {row} (point 0) then
    throw <| IO.userError "A zero with a positive extension was accepted"
  if !game.clean table canonical 0 {row} (point 1) then
    throw <| IO.userError "The canonical-word obstruction was missed"
  if game.clean table canonical 1 {row} (point 1) then
    throw <| IO.userError "An allowed noncanonical word was rejected"
  for j in [0, 1, 2] do
    for side in [false, true] do
      for missing in [false, true] do
        let expected := j == 1 || (j == 2) == side
        if compare j side missing != expected then
          throw <| IO.userError "Comparison on overlapping lists failed"
  IO.println "Verified 1024 labels, six search or compatibility checks and 12 list comparisons"
