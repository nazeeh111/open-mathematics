import WordCheck

/-!
Read two lines from standard input, a binary label word and decimal
cell ranks in row-major order. See verification.md for the conventions.
-/
namespace ThreeRows.Text

def readDigit : Char → Option Nat
  | '0' => some 0
  | '1' => some 1
  | _ => none

def replay (word order : String) : Bool := Id.run do
  let some bits := word.trim.toList.mapM readDigit | return false
  let some ranks := (order.trim.splitOn " ").mapM String.toNat? | return false
  return Witness.verify bits.toArray ranks.toArray

end ThreeRows.Text

def main : IO UInt32 := do
  let input ← IO.getStdin
  let w ← input.getLine
  let z ← input.getLine
  if ThreeRows.Text.replay w z then
    IO.println "valid stack"
    return 0
  IO.println "invalid stack"
  return 1
