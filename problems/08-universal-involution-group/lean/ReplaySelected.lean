import Lean.Replay

/-!
Kernel replay of the entire logical dependency closure of the named roots
over Std. This executable is outside the mathematical proof. In particular
it requires only the literal definitions produced by sample elaboration.
No tactics or term elaborators are executed during replay.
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
    let some ci := env.toKernelEnv.find? x | throw <| IO.userError s!"missing declaration {x}"
    if let .axiomInfo _ := ci then
      unless allowed.contains x do throw <| IO.userError s!"{root} uses {x}"
      foundations := foundations.insert x
    if let .inductInfo info := ci then
      pending := info.all ++ info.ctors ++ pending
    for n in ci.getUsedConstantsAsSet do
      if !(visited.contains n) then pending := n :: pending
  IO.println s!"{root} uses {foundations.toList}"

private def dependencies (base env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut pending := roots
  let mut decls : Std.HashMap Name ConstantInfo := {}
  while !pending.isEmpty do
    let x :: tail := pending | break
    pending := tail
    if base.contains x || decls.contains x then continue
    let some ci := env.toKernelEnv.find? x | throw <| IO.userError s!"missing declaration {x}"
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"refusing local axiom {x}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"nonlogical dependency {x}"
    decls := decls.insert x ci
    if let .inductInfo info := ci then
      pending := info.all ++ info.ctors ++ pending
    for y in ci.getUsedConstantsAsSet do
      if !(decls.contains y) then pending := y :: pending
  return decls

/-- Shared declarations from two stages must be identical. In particular,
    a later definition cannot replace an independently checked one. -/
private def same : ConstantInfo → ConstantInfo → Bool
  | .defnInfo x, .defnInfo y => x == y
  | .thmInfo x, .thmInfo y => x == y
  | .opaqueInfo x, .opaqueInfo y => x == y
  | .inductInfo x, .inductInfo y =>
    x.toConstantVal == y.toConstantVal && x.numParams == y.numParams &&
    x.numIndices == y.numIndices && x.all == y.all && x.ctors == y.ctors &&
    x.numNested == y.numNested && x.isRec == y.isRec && x.isUnsafe == y.isUnsafe &&
    x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y => x == y
  | .recInfo x, .recInfo y => x == y
  | _, _ => false

private def extendChecked (base previous : Environment) (args : List String) :
    IO Environment := do
  let m :: roots := args | throw <| IO.userError "expected module and theorem names"
  if roots.isEmpty then throw <| IO.userError "missing theorem names"
  let whole ← importModules #[{ module := m.toName }] {}
  let names := roots.map String.toName
  for r in names do
    if base.contains r then throw <| IO.userError s!"{r} is in the base"
    let some (.thmInfo _) := whole.toKernelEnv.find? r
      | throw <| IO.userError s!"expected a theorem {r}"
  IO.println s!"Auditing imported theorem bodies in {m}"
  for r in names do audit whole r
  let all ← dependencies base whole names
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in all.toList do
    if let some existing := previous.toKernelEnv.find? n then
      unless same existing ci do
        throw <| IO.userError s!"definition changed between stages: {n}"
    else
      decls := decls.insert n ci
  IO.println s!"Replaying {decls.size} new dependencies over Std ({all.size} in closure)"
  (← IO.getStdout).flush
  let mut checked := previous
  let mut replayed := 0
  for mod in whole.header.moduleNames, data in whole.header.moduleData do
    -- A library prefix alone does not imply membership in the base.
    -- Replay every dependency absent from the actual environment.
    let mut block : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if decls.contains ci.name && (checked.toKernelEnv.find? ci.name).isNone then
        block := block.insert ci.name ci
    unless block.isEmpty do
      IO.println s!"Replaying {mod} ({block.size} entries)"
      (← IO.getStdout).flush
      -- Private declarations in distinct modules may share a user name.
      -- Keep every checked kernel declaration and discard the previous
      -- module's auxiliary elaborator index before starting the next one.
      let env ← checked.replay block
      checked := Environment.ofKernelEnv env.toKernelEnv
      replayed := replayed + block.size
  if replayed != decls.size then
    throw <| IO.userError s!"incomplete replay ({replayed} of {decls.size})"
  for (n,ci) in all.toList do
    let some output := checked.toKernelEnv.find? n | throw <| IO.userError s!"missing output {n}"
    unless same output ci do throw <| IO.userError s!"changed during kernel replay: {n}"
  IO.println "Auditing kernel replay"
  for r in names do audit checked r
  IO.println s!"Kernel replay passed for {m} over Std ({all.size} entries)."
  (← IO.getStdout).flush
  return checked

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Std }] {}
  if args != ["staged"] then
    discard <| extendChecked base base args
    return
  -- Stages share the newly checked environment only. Neither the original
  -- module environments nor a disk cache can supply trusted declarations.
  let mut checked := base
  let input ← IO.getStdin
  repeat
    IO.println "Ready for a module and its roots, or done followed by a checked root."
    (← IO.getStdout).flush
    let line ← input.getLine
    if line.isEmpty then throw <| IO.userError "staged replay ended prematurely"
    let fields := (line.trim.splitOn " ").filter (fun s => !s.isEmpty)
    match fields with
    | ["done",root] =>
      if base.contains root.toName then throw <| IO.userError "expected local root"
      audit checked root.toName
      IO.println s!"Staged kernel replay finished at {root}."
      break
    | _ => checked ← extendChecked base checked fields
