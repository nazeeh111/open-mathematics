import Lean
import Lean.Replay

/-! Resubmit the logical declarations of the project to the kernel.
Only Lean and Std are imported into the initial environment. Read
dependencies in module order from a separate environment. -/

open Lean

def main (args : List String) : IO Unit := do
  let auditOnly := args.head? == some "audit"
  let args := if auditOnly then args.drop 1 else args
  if args.isEmpty then
    throw (IO.userError "expected Lean module names")
  initSearchPath (← findSysroot)
  let core : Array Import := #[⟨`Lean,false⟩,⟨`Std,false⟩]
  let roots : Array Import := args.toArray.map fun s => ⟨s.toName,false⟩
  let base ← importModules core {}
  let built ← importModules (core ++ roots) {}
  let mut env := base
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut theorems := 0
  let mut skipped := 0
  let mut shared := 0
  let mut deps : CollectAxioms.State := {}
  for name in built.header.moduleNames, m in built.header.moduleData do
    if base.header.moduleNames.contains name then continue
    modules := modules + 1
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for c in m.constants do
      -- Lean also stores internal compiler specializations and lifted
      -- lambdas as nonlogical declarations without bodies.
      if c.isAxiom && !(c.isUnsafe && c.name.isInternal) then
        throw (IO.userError s!"Unexpected postulate {c.name}")
      if c.getUsedConstantsAsSet.contains ``sorryAx then
        throw (IO.userError s!"Admission in {c.name}")
      -- Skip compiler-only code. A logical dependency on an omitted
      -- constant would be rejected by the kernel during replay.
      if c.isPartial || c.isUnsafe then
        if c.isTheorem then throw (IO.userError s!"Skipped theorem {c.name}")
        skipped := skipped + 1
        continue
      if let some old := seen[c.name]? then
        -- Separate imports may materialize the very same equation
        -- theorem. Require equality of its statement and proof.
        unless c.isTheorem && old.isTheorem && old.levelParams == c.levelParams &&
            old.type == c.type && old.value? == c.value? do
          throw (IO.userError s!"Inconsistent repeated declaration {c.name}")
        shared := shared + 1
        continue
      if c.isTheorem then
        theorems := theorems + 1
        let (_, next) := (CollectAxioms.collect c.name built).run deps
        deps := next
        for u in deps.axioms do
          unless [``propext,``Classical.choice,``Quot.sound].contains u do
            throw (IO.userError s!"Unexpected dependency {u} at {c.name}")
      batch := batch.insert c.name c
      seen := seen.insert c.name c
    if auditOnly then continue
    IO.println s!"Rechecking {name} ({batch.size} declarations)"
    (← IO.getStdout).flush
    -- The elaborator's per-module name index strips private prefixes.
    -- Use a fresh index per module, retaining exactly the kernel's
    -- checked environment, with every private full name intact.
    let checked ← env.replay batch
    env := Environment.ofKernelEnv checked.toKernelEnv
    for (key, _) in batch do
      unless env.constants.contains key do
        throw (IO.userError s!"Missing after replay: {key}")
  if theorems == 0 then throw (IO.userError "no theorems in replay")
  IO.println s!"Dependencies checked for all {theorems} theorem declarations in {modules} project modules."
  IO.println s!"Combined dependencies: {deps.axioms}"
  if auditOnly then return
  for (key, _) in seen do
    unless env.constants.contains key do
      throw (IO.userError s!"Missing from final kernel environment: {key}")
  IO.println s!"Skipped {skipped} nonlogical compiler declarations."
  IO.println s!"Checked {shared} repeated equation theorems against earlier proofs."
  IO.println s!"Kernel replay passed for {seen.size} declarations in {modules} modules, including {theorems} theorems."
