import KernelQuick
import Lean.Data.Json

/-! Runtime comparison with independent wall, placement and word data.
Each input is a JSON list of natural numbers with decimal encoding. -/

open Lean PalletLoading.Waste

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut count := 0
  let mut direct := 0
  let mut solved := 0
  let mut positive := 0
  let mut used := 0
  let mut largest := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let data ← IO.ofExcept (Json.parse line)
    let args ← IO.ofExcept (fromJson? (α := List Nat) data)
    match args with
    | A::B::u::v::n::K::W::H::a::b::m::tag::answer::digits =>
      unless answer < 2 && digits.all (fun d => d < 2) do
        throw <| IO.userError s!"non-binary replay field at {count}"
      let result := kernel A B u v n
      let kind := match result with
        | .no => 0
        | .yes => 1
        | .search _ => 2
      unless result.board == ⟨W,H,a,b,m⟩ && K == parameter A B u v n && tag == kind do
        throw <| IO.userError s!"kernel mismatch at {count}: {repr result}"
      let code := digits.map (· == 1)
      let ok := Quick.run A B u v n code
      if W*H ≤ 49 then
        unless ok == verify A B u v n code do
          throw <| IO.userError s!"direct verification mismatch at {count}"
        direct := direct+1
      unless ok == (answer == 1) do
        throw <| IO.userError s!"decision mismatch at {count}: {ok}"
      if kind != 2 then solved := solved+1
      if ok then
        positive := positive+1
        if !code.isEmpty then used := used+1
      largest := max largest (max A B).log2
      count := count+1
      if count % 200 == 0 then
        IO.println s!"Checked {count} records."
        output.flush
    | _ => throw <| IO.userError "invalid kernel comparison record"
  IO.println s!"{count} input records matched, including {solved} arithmetic cases."
  IO.println s!"{positive} accepted, {used} with nonempty binary words."
  IO.println s!"Compared the original and optimized readers directly on {direct} records."
  IO.println s!"The longest board dimension used {largest+1} bits."
