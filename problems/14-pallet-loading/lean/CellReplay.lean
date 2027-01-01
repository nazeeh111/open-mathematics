import CellCompile
import CellMonotone
import CellCoverage
import CellEnds

/-!
A numerical interface for differential testing. Each nonnegative
integer row describes two axes followed by the southwest constant.
The proof of the compiler's correctness is in CellCompile.
-/
namespace PalletLoading.Cells.Demo

def readLit (v : ℕ) : Lit ℕ :=
  if v < 2 then .fixed (v == 1) else .choice ((v-2)/2) (v%2 == 1)

def readAxis (r : Array ℕ) (off : ℕ) : Axis ℕ where
  side t := readLit r[off+t.toNat]!
  available s t := r[off+2+2*s.toNat+t.toNat]! == 1
  threshold t l u := r[off+6+4*t.toNat+2*l.toNat+u.toNat]! == 1
  dummy t := r[off+14+t.toNat]! == 1
  present t := r[off+16+t.toNat]! == 1

def mask (f : Assignment ℕ → Bool) : ℕ :=
  (List.range 16).foldl (fun n i => if f (fun k => i.testBit k) then n + 2^i else n) 0

def replay (r : Array ℕ) : List ℕ :=
  let x := readAxis r 0
  let y := readAxis r 18
  let c := r[36]!
  let bans := clauses x y c
  [mask (localProbe x y c),mask (check bans),bans.length]

end PalletLoading.Cells.Demo

open PalletLoading.Cells.Demo

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let raw ← stdin.getLine
    if raw.isEmpty then break
    let row ← (raw.trim.splitOn " ").mapM fun t =>
      match t.toNat? with
      | some v => pure v
      | none => throw (IO.userError "invalid integer")
    if row.length != 37 then throw (IO.userError "expected 37 fields")
    IO.println (String.intercalate " " ((replay row.toArray).map toString))
