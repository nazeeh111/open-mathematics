import HoleNormalize
import Lean.Data.Json

/-! Runtime cross-checks at cell level and for the original five
integers, including powers of two far beyond machine-word size. -/

open Lean PalletLoading.Hole

def main : IO Unit := do
  let input ← IO.getStdin
  let mut records := 0
  let mut positions := 0
  let mut large := 0
  let mut accepted := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let data ← IO.ofExcept (Json.parse line)
    let row ← IO.ofExcept (fromJson? (α := List Nat) data)
    match row with
    | [W,H,a,b,n,x,y,maskOK,whereOK,spareOK] =>
      unless maskOK < 2 && spareOK < 2 do
        throw <| IO.userError s!"non-binary replay field at {records}"
      let expected := if whereOK=0 then none else some (whereOK-1)
      let answer := locate W H a b
      unless answer == expected do
        throw <| IO.userError s!"site mismatch at {records}: {answer}, expected {expected}"
      let covered := fixed W H a b x y
      unless covered == (maskOK == 1) do
        throw <| IO.userError s!"mask mismatch at {records}: {covered}"
      let ok := single W H a b n
      unless ok == (spareOK == 1) do
        throw <| IO.userError s!"single mismatch at {records}: {ok}"
      records := records+1
      if covered then positions := positions+1
      if ok then accepted := accepted+1
      large := max large (max W H).log2
    | _ => throw <| IO.userError "bad comparison record"
  IO.println s!"Matched {records} records with {positions} tileable masks."
  IO.println s!"The five-integer test accepted {accepted} records."
  IO.println s!"The largest board dimension used {large+1} bits."
