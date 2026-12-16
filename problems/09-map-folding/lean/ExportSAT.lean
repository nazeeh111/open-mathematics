import ToThreeSAT

/-! Export the exact three-literal formula for one raw label word.
The Lean theorems refer to the finite triples, before DIMACS formatting.
Use one-based variable numbers when printing DIMACS. -/
namespace ThreeRows.ToSAT

def signedNumber (z : Nat × Bool) :=
  (if z.2 then "" else "-") ++ toString (z.1 + 1)

def output (w : String) : IO Unit := do
  let digits := (w.trim.toList.map fun c =>
    if c == '0' then 0 else if c == '1' then 1 else 2).toArray
  let n := (digits.size+3)/5
  let vars := if proper digits n then (3*n)^2 else 1
  let cl := fromWord digits
  IO.println s!"p cnf {vars} {cl.length}"
  for row in cl do
    IO.println (String.intercalate " " (row.toArray.toList.map signedNumber) ++ " 0")

end ThreeRows.ToSAT

def main (args : List String) : IO Unit := do
  let src ← IO.getStdin
  if args == ["batch"] then
    repeat
      let line ← src.getLine
      if line.isEmpty then break
      ThreeRows.ToSAT.output line
  else if args.isEmpty then
    ThreeRows.ToSAT.output (← src.getLine)
  else
    throw (IO.userError "expected a single word on stdin or batch")
