import FrameDichotomy

/-! Convert the labels, with no change of row or column numbering.

    lean --run lean/FormatCLI.lean group 2 1110101111010
    lean --run lean/FormatCLI.lean raw 2 5 0110000000101
    lean --run lean/FormatCLI.lean pack 2 1110101111010
    lean --run lean/FormatCLI.lean unpack 2 CODE
    lean --run lean/FormatCLI.lean decide CODE

The first prints the width and the grouped bits. The second prints
the original bits. Pack and unpack include the unary width and every
tag. The last command gives the two-row verdict on an arbitrary binary
code. Use the token "empty" for the 1 by 1 map.
Without arguments, read one command per line.
-/
namespace MapFormats

def parseBits (s : String) : Option (List Bool) :=
  if s == "empty" then some []
  else if !s.isEmpty && s.toList.all (fun x => x == '0' || x == '1') then
    some (s.toList.map (· == '1'))
  else none

def showBits (v : List Bool) : String :=
  if v.isEmpty then "empty" else String.mk (v.map (fun x => if x then '1' else '0'))

def translate : List String → Option String
  | ["group",rows,bits] => do
      let h ← rows.toNat?
      let w ← parseBits bits
      let (n,z) := record h w.toArray
      if n=0 then none else some s!"{n} {showBits z}"
  | ["raw",rows,width,bits] => do
      let h ← rows.toNat?
      let n ← width.toNat?
      let a ← parseBits bits
      if 0<h ∧ 0<n ∧ a.length=count h n then some (showBits (convert h n a).toList)
      else none
  | ["pack",rows,bits] => do
      let h ← rows.toNat?
      let w ← parseBits bits
      if (record h w.toArray).1=0 then none
      else some (showBits (writeFrame h w.toArray).toList)
  | ["unpack",rows,bits] => do
      let h ← rows.toNat?
      let z ← parseBits bits
      let w := readFrame h z.toArray
      if 0<(record h w).1 ∧ writeFrame h w=z.toArray then some (showBits w.toList)
      else none
  | ["decide",bits] => do
      let z ← parseBits bits
      if Morgan.Chart.accepts (readFrame 2 z.toArray) then some "fold" else some "no fold"
  | _ => none

end MapFormats

def main (args : List String) : IO Unit := do
  let answer := fun cmd => IO.println ((MapFormats.translate cmd).getD "invalid")
  if args.isEmpty then
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      answer (line.trim.splitOn " ")
  else answer args
