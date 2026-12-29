import PowerCases

/-!
Data are compiled to balanced tables of natural-number literals.
There is no proof-producing code in the table reader. A mistaken
parse just gives a different input to the same checked tests.

Every list starts with a 16-bit count at the least significant end.
A monomial uses at most five nonzero one-based byte indices. Square
multipliers carry a zero-based byte index, and pair multipliers carry
one orientation bit followed by an eleven-bit relation index.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal

private def constValue (x _ : Nat) : Nat := x
private def selectSide (k : Nat) (a b : Nat → Nat) (i : Nat) :=
  if i < k then a i else b i

open Lean in
private def makeTable (items : Array Nat) (lo hi : Nat) : Nat → Expr
  | 0 => mkApp (mkConst ``constValue) (mkRawNatLit items[lo]!)
  | d+1 =>
    if lo+1 < hi then
      let k := (hi+lo)/2
      mkApp3 (mkConst ``selectSide) (mkRawNatLit k)
        (makeTable items lo k d) (makeTable items k hi d)
    else mkApp (mkConst ``constValue) (mkRawNatLit items[lo]!)

elab "powerTable%" "[" vals:num,* "]" : term => do
  let numbers := vals.getElems.map fun v => v.getNat
  if numbers.isEmpty then throwError "Missing entries"
  return makeTable numbers 0 numbers.size 16

def readCells {α : Type} (w : Nat) (f : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | t+1, x => f (x % 2^w) :: readCells w f t (x >>> w)

def cells {α : Type} (w : Nat) (f : Nat → α) (x : Nat) :=
  readCells w f (x % 65536) (x >>> 16)

def coord (i : Nat) : Index := ⟨i % 256, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

def readMon : Nat → Nat → Mon
  | 0, _ => []
  | t+1, x =>
    if x = 0 then [] else coord (x % 256 - 1) :: readMon t (x >>> 8)

def readRow (x : Nat) : Row := cells 40 (readMon 5) x
def readProof (x : Nat) : Witness := cells 48 (fun z => (coord z, readMon 5 (z >>> 8))) x
def readLeaf (x : Nat) : List Nat := cells 11 id x
def readPair (x : Nat) : Equation :=
  cells 52 (fun z => ⟨z % 2 == 1,(z >>> 1) % 2048,readMon 5 (z >>> 12)⟩) x

end UniversalInvolutionGroup.PC.Power.Ideal
