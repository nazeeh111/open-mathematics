import SupportCode
import Lean.Data.Json

/-! Check the executable one-number reader against externally supplied
unpacked probe fields and direct orientation-count comparisons. -/

open Lean PalletLoading.Support

private def fields (p : Probe) : List Nat := [p.u,p.v,p.r,p.s,p.m]

def main : IO Unit := do
  let input ← IO.getStdin
  let mut rows := 0
  let mut decoded := 0
  let mut accepted := 0
  let mut width := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let obj ← IO.ofExcept (Json.parse line)
    let args ← IO.ofExcept (fromJson? (α := List Nat) obj)
    match args with
    | W::H::a::b::n::c::expected::rest =>
      let answer := Code.check W H a b n c
      unless answer == (expected == 1) do
        throw <| IO.userError s!"decision mismatch on row {rows}"
      if answer then accepted := accepted+1
      if !rest.isEmpty then
        let N := fieldLimit W H a b
        let T := Code.base N
        let got := fields (Code.unpack N (c%T)) ++ fields (Code.unpack N (c/T))
        unless got == rest do
          throw <| IO.userError s!"field mismatch on row {rows}"
        decoded := decoded+1
      width := max width (c.log2+1)
      rows := rows+1
    | _ => throw <| IO.userError "invalid comparison record"
  IO.println s!"Compared {rows} decisions and {decoded} decoded pairs, with {accepted} rejections."
  IO.println s!"The longest input certificate had {width} bits."
