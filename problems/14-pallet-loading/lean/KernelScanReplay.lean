import KernelScans
import Lean.Data.Json

/-! Runtime comparison of the reference cell-pass accounting against
an independent cell-set implementation. -/

open Lean PalletLoading.Waste

def main : IO Unit := do
  let input ← IO.getStdin
  let mut records := 0
  let mut visits := 0
  let mut accepted := 0
  let mut failures := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let data ← IO.ofExcept (Json.parse line)
    let row ← IO.ofExcept (fromJson? (α := List Nat) data)
    match row with
    | W::H::a::b::n::ok::charge::digits =>
      unless ok < 2 && digits.all (fun d => d < 2) do
        throw <| IO.userError s!"non-binary replay field at {records}"
      let bits := digits.map (· == 1)
      let result := Quick.inspect W H a b n bits
      unless result.1 == (ok == 1) && result.2 == charge do
        throw <| IO.userError s!"reading discrepancy at {records}: {result}"
      unless result.2 ≤ 300*(bits.length+1)^4 do
        throw <| IO.userError s!"excess charge at {records}"
      if result.1 then accepted := accepted+1
      if !result.1 && result.2 != 0 then failures := failures+1
      visits := max visits result.2
      records := records+1
    | _ => throw <| IO.userError "bad charge record"
  IO.println s!"Matched {records} scan records, including {accepted} accepted words."
  IO.println s!"Rejected {failures} words after entering the geometry phase."
  IO.println s!"Maximum cell-pass charge {visits}."
