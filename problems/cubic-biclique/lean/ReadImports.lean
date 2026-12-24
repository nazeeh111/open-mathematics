import Lean.Elab.ParseImportsFast

/-! Read the actual import headers with the same parser used by Lake. -/
def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let name := line.trim
    let deps ← Lean.parseImports' (← IO.FS.readFile name) name
    output.putStrLn (String.intercalate " " (deps.toList.map fun imp => imp.module.toString))
    output.flush
