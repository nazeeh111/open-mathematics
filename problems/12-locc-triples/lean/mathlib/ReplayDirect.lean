import Lean
import Lean.Replay

/-!
Replay the selected theorems and their complete logical dependencies into a
fresh Lean 4.19 kernel environment. This file imports the verifier only.
The loaded proof environment supplies declaration data, never a trusted base.
-/

open Lean

namespace VerifyLOCC

def closure (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let allowed := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if selected.contains name then continue
    let some ci := env.find? name | throw <| IO.userError s!"Missing declaration {name}"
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

def verify (moduleName : Name) (roots : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := moduleName}] {} 0
  for n in roots do
    let some (.thmInfo _) := env.find? n
      | throw <| IO.userError s!"Requested theorem {n} was not found"
  let constants ← closure env roots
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

end VerifyLOCC

def main (args : List String) : IO Unit := do
  match args with
  | mod :: first :: rest => VerifyLOCC.verify mod.toName ((first::rest).map String.toName)
  | _ => throw <| IO.userError "Usage: lean --run ReplayDirect.lean MODULE THEOREM [THEOREM ...]"
