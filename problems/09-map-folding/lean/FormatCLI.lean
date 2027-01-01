import GroupedInput

/-! Convert the labels, with no change of row or column numbering.

    lean --run lean/FormatCLI.lean group 2 1110101111010
    lean --run lean/FormatCLI.lean raw 2 5 BITS

The first prints the width and the grouped bits. The second prints
the original bits. Use the token "empty" for the 1 by 1 map.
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
