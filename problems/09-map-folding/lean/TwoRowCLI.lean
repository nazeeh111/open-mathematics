import CyclicChart

/-! Usage after a build, with LEAN_PATH set to the build directory:
    lean --run TwoRowCLI.lean 1110101111010 1000010000001
With no arguments, read one bit string per line. -/
open Morgan.Chart

def verdict (s : String) : String :=
  if s.toList.all (fun c => c=='0' || c=='1') then
    if accepts (s.toList.map (· == '1')).toArray then "fold" else "no fold"
  else "invalid alphabet"

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      IO.println (verdict line.trim)
  else
    for bits in args do
      IO.println s!"{bits}  {verdict bits}"
