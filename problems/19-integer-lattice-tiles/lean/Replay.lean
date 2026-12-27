import Lean
import Lean.Replay

/-!
Replay the proofs and every safe local declaration with its dependencies in a
fresh Lean 4.19 kernel environment. This file imports the verifier only.
The loaded proof environment supplies declaration data, never a trusted base.
-/

open Lean

namespace VerifyTiles

def closure (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let allowed := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if selected.contains name then continue
    let some ci := env.toKernelEnv.find? name | throw <| IO.userError s!"Missing declaration {name}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {name}"
    selected := selected.insert name ci
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains name do
        throw <| IO.userError s!"Rejected axiom {name}"
      IO.println s!"Accepted axiom {name}"
    | .inductInfo i =>
      for n in i.all do pending := n :: pending
    | .ctorInfo i => pending := i.induct :: pending
    | _ => pure ()
    for n in ci.getUsedConstantsAsSet do
      if !selected.contains n then pending := n :: pending
  return selected

/-- Follow the actual imports in the compiled files. We collect all safe
local declarations, including lemmas outside the final proof. The closure
above rejects any logical dependency on an unsafe or partial definition. -/
def projectDeclarations (top : Name) : IO (List Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := [top]
  let mut names := []
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let (part, _) ← readModuleData (← findOLean m)
    for dep in part.imports do
      unless #[`Mathlib, `Lean, `Std, `Init].contains dep.module.getRoot do
        todo := dep.module :: todo
    for decl in part.constants do
      unless decl.isUnsafe || decl.isPartial do
        if let .axiomInfo _ := decl then
          throw <| IO.userError s!"Local axiom {decl.name} in {m}"
        names := decl.name :: names
  IO.println s!"Checking {names.length} local declarations across {seen.size} project modules"
  return names

def verify (moduleName : Name) (roots : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := moduleName}] {} 0
  for n in roots do
    let some (.thmInfo _) := env.toKernelEnv.find? n
      | throw <| IO.userError s!"Requested theorem {n} was not found"
  let allNames ← projectDeclarations moduleName
  for n in roots do
    unless allNames.contains n do
      throw <| IO.userError s!"Requested theorem is not local: {n}"
  let constants ← closure env allNames
  IO.println s!"Replaying {constants.size} declarations into an empty environment"
  -- The elaborator's asynchronous name index is scoped to one module.
  -- In Lean 4.19 two private declarations from different modules can have
  -- the same user-facing name. Rebuild that index between modules while
  -- keeping exactly the kernel environment already checked.
  let mut groups : Array (Std.HashMap Name ConstantInfo) :=
    Array.replicate env.header.moduleNames.size {}
  for (n, ci) in constants do
    let some idx := env.getModuleIdxFor? n
      | throw <| IO.userError s!"No defining module for {n}"
    groups := groups.modify idx.toNat fun g => g.insert n ci
  (← IO.getStdout).flush
  let mut checked ← mkEmptyEnvironment
  let mut total := 0
  for group in groups do
    if group.isEmpty then continue
    let block ← checked.replay group
    checked := Environment.ofKernelEnv block.toKernelEnv
    if total / 10000 != (total + group.size) / 10000 then
      IO.println s!"Checked {total + group.size} declarations"
      (← IO.getStdout).flush
    total := total + group.size
  if total != constants.size then
    throw <| IO.userError "Incomplete replay"
  let kernel := checked.toKernelEnv
  for (n, _) in constants do
    if (kernel.find? n).isNone then
      throw <| IO.userError s!"Missing dependency after replay {n}"
  for n in roots do
    let some (.thmInfo _) := kernel.find? n
      | throw <| IO.userError s!"Missing replayed theorem {n}"
    IO.println s!"Kernel replay passed for {n}"

end VerifyTiles

def main (args : List String) : IO Unit := do
  match args with
  | mod :: first :: rest => VerifyTiles.verify mod.toName ((first::rest).map String.toName)
  | _ => throw <| IO.userError "Usage: lean --run Replay.lean MODULE THEOREM [THEOREM ...]"
