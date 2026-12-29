import Lean.Replay

/-!
Recheck the local declarations in an environment initialized only with
Std. This executable is never imported into the mathematical development.
It also checks transitive dependencies, including theorem bodies.
-/

open Lean

private def audit (env : Environment) (root : Name) : IO Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut pending := [root]
  let mut visited : NameSet := {}
  let mut foundations : NameSet := {}
  while !pending.isEmpty do
    let x :: tail := pending | break
    pending := tail
    if visited.contains x then continue
    visited := visited.insert x
    let some ci := env.find? x | throw <| IO.userError s!"missing declaration {x}"
    if let .axiomInfo _ := ci then
      unless allowed.contains x do throw <| IO.userError s!"{root} uses {x}"
      foundations := foundations.insert x
    for n in ci.getUsedConstantsAsSet do
      if !(visited.contains n) then pending := n :: pending
  IO.println s!"{root} uses {foundations.toList}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let m :: roots := args | throw <| IO.userError "expected module and theorem names"
  if roots.isEmpty then throw <| IO.userError "missing theorem names"
  let base ← importModules #[{ module := `Std }] {}
  let whole ← importModules #[{ module := m.toName }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in whole.header.moduleNames, data in whole.header.moduleData do
    if mod.getRoot == `Init || mod.getRoot == `Std then continue
    IO.println s!"replaying {mod} ({data.constants.size})"
    for ci in data.constants do
      if base.constants.map₁.contains ci.name then continue
      -- No new axiom is introduced by replay, including compiler
      -- auxiliaries without bodies. Any dependency on an omitted
      -- declaration fails in the fresh environment.
      if let .axiomInfo _ := ci then continue
      decls := decls.insert ci.name ci
  for r in roots do
    unless decls.contains r.toName do throw <| IO.userError s!"{r} is not local"
  IO.println "Auditing imported theorem bodies"
  for r in roots do audit whole r.toName
  let checked ← base.replay decls
  IO.println "Auditing kernel replay"
  for r in roots do audit checked r.toName
  IO.println s!"Kernel replay passed over Std ({decls.size} local entries)."
