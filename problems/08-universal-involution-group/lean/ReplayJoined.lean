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

/-!
This optional release check depends on the driver's validated execution
records. It is not a standalone proof. The driver checks the successful
kernel replays, the roots, and the exact source and object digests before
and after this operation. The ordinary verifier runs from scratch.

Reconstruct precisely the logical closures checked by the preceding runs.
Keep only their intersection with the closing dependencies. No compiled
implementation, local axiom, or original module extension is imported.
-/

private abbrev VerifiedMap := Std.HashMap Name ConstantInfo

private def identical (x y : ConstantInfo) : Bool :=
  same x y && x.name == y.name && x.levelParams == y.levelParams && x.type.equal y.type &&
  match x,y with
  | .thmInfo a, .thmInfo b => a.value.equal b.value
  | .defnInfo a, .defnInfo b => a.value.equal b.value
  | .opaqueInfo a, .opaqueInfo b => a.value.equal b.value
  | .recInfo a, .recInfo b =>
    a.rules.length == b.rules.length && (a.rules.zip b.rules).all fun (u,v) => u.rhs.equal v.rhs
  | _, _ => true

private def selected (base : Environment) (old : VerifiedMap)
    (args : List String) : IO VerifiedMap := do
  let mod :: count :: names := args | throw (IO.userError "expected verified input")
  if names.isEmpty then throw (IO.userError "empty verified input")
  let some expected := count.toNat? | throw (IO.userError "bad closure count")
  let env ← importModules #[{ module := mod.toName }] {}
  let roots := names.map String.toName
  for n in roots do
    if base.contains n then throw (IO.userError s!"nonlocal input {n}")
    let some (.thmInfo _) := env.toKernelEnv.find? n
      | throw (IO.userError s!"expected a proved theorem {n}")
  let items ← dependencies base env roots
  unless items.size == expected do throw (IO.userError s!"unexpected closure size for {mod}")
  let mut merged := old
  let mut shared := 0
  for (n,ci) in items do
    if let some earlier := old[n]? then
      unless identical earlier ci do throw (IO.userError s!"changed shared declaration {n}")
      shared := shared + 1
    else
      merged := merged.insert n ci
  IO.println s!"Matched {mod} closure of {items.size} entries, including {shared} shared entries."
  return merged

private def compareKernel (env : Environment) (items : VerifiedMap) : IO Unit := do
  for (n,ci) in items do
    let some c := env.toKernelEnv.find? n | throw (IO.userError s!"missing kernel entry {n}")
    unless c.name == n && identical ci c do throw (IO.userError s!"kernel mismatch {n}")

private def transfer (base whole : Environment) (all certified : VerifiedMap)
    (fresh : List Name) : IO Environment := do
  let mut state : ImportState := {
    moduleNames := base.header.moduleNames
    moduleData := base.header.moduleData
    regions := base.header.regions
  }
  let mut kept : VerifiedMap := {}
  let mut seen : NameSet := {}
  for mod in whole.header.moduleNames, data in whole.header.moduleData do
    let mut entries : Array ConstantInfo := #[]
    for ci in data.constants do
      let n := ci.name
      let some canonical := all[n]? | continue
      -- Different modules can generate the same public equation lemma.
      -- Check its identity, then keep a single copy from the audited closure.
      unless same canonical ci do throw (IO.userError s!"conflicting dependency {n}")
      if seen.contains n then continue
      seen := seen.insert n
      let some prior := certified[n]? | continue
      unless identical prior canonical do throw (IO.userError s!"different closing input {n}")
      if fresh.contains mod then continue
      if base.contains n then throw (IO.userError s!"shadowed base entry {n}")
      entries := entries.push prior
      kept := kept.insert n prior
    if entries.isEmpty then continue
    if state.moduleNames.contains mod then throw (IO.userError s!"duplicate module {mod}")
    let block : ModuleData := {
      imports := #[]
      constNames := entries.map (·.name)
      constants := entries
      extraConstNames := #[]
      entries := #[]
    }
    state := { state with
      moduleNames := state.moduleNames.push mod
      moduleData := state.moduleData.push block
    }
  if kept.isEmpty || kept.size >= all.size then
    throw (IO.userError "expected reused and fresh declarations")
  for (n,ci) in kept do
    let mut deps := ci.getUsedConstantsAsSet
    if let .inductInfo d := ci then
      for m in d.all ++ d.ctors do deps := deps.insert m
    for d in deps do
      if !base.contains d && !kept.contains d then
        throw (IO.userError s!"unverified edge from {n} to {d}")
  let joined ← withImporting <| finalizeImport state base.header.imports {} 0 false false
  compareKernel joined kept
  IO.println s!"Retained {kept.size} previously verified dependencies out of {all.size}."
  return joined

private def fields : IO (List String) := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then throw (IO.userError "incomplete driver input")
  return (line.trim.splitOn " ").filter (fun s => !s.isEmpty)

def main (args : List String) : IO Unit := do
  let top :: names := args | throw (IO.userError "missing closing module")
  if names.isEmpty then throw (IO.userError "missing closing theorems")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Std}] {}
  let mut certified : VerifiedMap := {}
  let mut groups := 0
  repeat
    let line ← fields
    if line == ["end"] then break
    certified ← selected base certified line
    groups := groups + 1
  if groups < 2 then throw (IO.userError "missing independent input")
  let fresh := top.toName :: (← fields).map String.toName
  let whole ← importModules #[{module := top.toName}] {}
  let roots := names.map String.toName
  for n in roots do
    let some (.thmInfo _) := whole.toKernelEnv.find? n
      | throw (IO.userError s!"expected closing theorem {n}")
  let all ← dependencies base whole roots
  let joined ← transfer base whole all certified fresh
  let checked ← extendChecked base joined args
  compareKernel checked all
  IO.println s!"Residual kernel replay checked {top} subject to the driver's prior replay records."
