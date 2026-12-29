import RAMTotal
import Lean.Data.Json

/-! Runtime comparison of the five binary strings, certificate,
result, maximum magnitude, action count and quadratic charge. -/

open Lean PalletLoading.Waste.RAM

private def binary (s : String) : IO (List Bool) := do
  unless s.toList.all (fun c => c == '0' || c == '1') do
    throw <| IO.userError "nonbinary source or certificate"
  return s.toList.map (· == '1')

private def number (s : String) : IO Nat := do
  match s.toNat? with
  | some n => return n
  | none => throw <| IO.userError "invalid numeric expectation"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut count := 0
  let mut yes := 0
  let mut longest := 0
  let mut large := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let data ← IO.ofExcept (Json.parse line)
    let row ← IO.ofExcept (fromJson? (α := List String) data)
    match row with
    | [W,H,a,b,n,word,target,ticks,peak,charge] =>
      unless target == "0" || target == "1" do
        throw <| IO.userError "invalid expected answer"
      let x : Binary.Input := ⟨← binary W,← binary H,← binary a,← binary b,← binary n⟩
      let v ← binary word
      let ans := Binary.verify x v
      let time ← number ticks
      let bound ← number peak
      let price ← number charge
      unless ans.1 == (target == "1") && ans.2.steps == time && ans.2.peak == bound &&
          ans.2.charge == price do
        throw <| IO.userError s!"mismatch at {count}, got {repr ans}"
      if ans.1 then yes := yes+1
      longest := max longest x.size
      large := max large ans.2.bits
      count := count+1
    | _ => throw <| IO.userError "expected ten string fields"
  if count == 0 then throw <| IO.userError "empty comparison"
  IO.println s!"Matched {count} binary records, including {yes} accepted codes."
  IO.println s!"Largest five-field input {longest} bits, largest signed width {large} bits."
