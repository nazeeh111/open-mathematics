import RAMExecution
import Lean.Data.Json

/-! Runtime comparison of every outcome field, the arithmetic
bill, total bill and acceptance. -/

open Lean PalletLoading.Waste

def main : IO Unit := do
  let input ← IO.getStdin
  let mut rows := 0
  let mut accepts := 0
  let mut maxbits := 0
  let mut maxsteps := 0
  let mut maxprice := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let data ← IO.ofExcept (Json.parse line)
    let values ← IO.ofExcept (fromJson? (α := List Nat) data)
    match values with
    | A::B::u::v::n::ok::ticks::peak::charge::frontTicks::frontPeak::K::tag::W::H::a::b::count::bits =>
      unless (ok == 0 || ok == 1) && bits.all (fun d => d == 0 || d == 1) do
        throw <| IO.userError s!"nonbinary field at {rows}"
      let code := bits.map (· == 1)
      let f := RAM.front A B u v n
      let kind := match f.val.1 with
        | .no => 0
        | .yes => 1
        | .search _ => 2
      unless kind == tag && f.val.1.board == ⟨W,H,a,b,count⟩ && f.val.2 == K do
        throw <| IO.userError s!"front mismatch at {rows}"
      unless f.trace.steps == frontTicks && f.trace.peak == frontPeak do
        throw <| IO.userError s!"front charge mismatch at {rows}: {repr f.trace} vs {frontTicks}, {frontPeak}"
      let t := RAM.run A B u v n code
      unless t.1 == (ok == 1) && t.2.steps == ticks && t.2.peak == peak && t.2.charge == charge do
        throw <| IO.userError s!"run mismatch at {rows}: {repr t} vs {ok}, {ticks}, {peak}, {charge}"
      if t.1 then accepts := accepts+1
      maxbits := max maxbits t.2.bits
      maxsteps := max maxsteps t.2.steps
      maxprice := max maxprice t.2.charge
      rows := rows+1
    | _ => throw <| IO.userError "bad register comparison record"
  if rows == 0 then throw <| IO.userError "empty register comparison"
  IO.println s!"Matched {rows} register records with {accepts} accepted words."
  IO.println s!"Maximum signed width {maxbits} bits."
  IO.println s!"Maximum action count {maxsteps}."
  IO.println s!"Maximum quadratic charge {maxprice}."
