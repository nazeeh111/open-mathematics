import FlatChart

/-! Usage after a joint build, with LEAN_PATH set to the build directories:
    lean --run TwoRowCLI.lean 1110101111010 1000010000001
    lean --run TwoRowCLI.lean flat 1110101111010 1000010000001
Without bit strings, read one per line. Use flat to store the six
interval answers at a single address. Both programs read the same bits. -/
open Morgan.Chart

def verdict (s : String) (flat : Bool := false) : String :=
  if s.toList.all (fun c => c=='0' || c=='1') then
    let w := (s.toList.map (· == '1')).toArray
    let ok := if flat then Flat.decideMap w else accepts w
    if ok then "fold" else "no fold"
  else "invalid alphabet"

def main (args : List String) : IO Unit := do
  let flat := args.head? == some "flat"
  let inputs := if flat then args.drop 1 else args
  if inputs.isEmpty then
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      IO.println (verdict line.trim flat)
  else
    for bits in inputs do
      IO.println s!"{bits}  {verdict bits flat}"
