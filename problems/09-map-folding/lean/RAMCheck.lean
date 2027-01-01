import RAMExact

/-!
Exercise the counted interpreter. From a verified build use

    lean -j1 -s 131072 --run lean/RAMCheck.lean 1110101111010 1000010000001

The interpreter charges both branches, tries all padded splits, and
expands repeated arithmetic. Use TwoRowCLI.lean for routine decisions.
-/
open Morgan.Chart.RAM

def main (args : List String) : IO Unit := do
  for a in args do
    if !a.toList.all (fun c => c == '0' || c == '1') then
      throw (IO.userError "Use binary input")
    let w := (a.toList.map (· == '1')).toArray
    let z := parser.timed w
    let cost := if Morgan.Chart.localTest w then full (Morgan.Packed.columns w)
                else 131 + 324*Morgan.Packed.columns w
    unless z.value == Morgan.Chart.Flat.decideMap w && z.steps == cost do
      throw (IO.userError s!"Disagreement on {a}")
    let outcome := if z.value then "fold" else "reject"
    let input := if a.isEmpty then "empty" else a
    IO.println s!"{input} {outcome} {parser.bits w} bits {z.steps} steps"
    (← IO.getStdout).flush
