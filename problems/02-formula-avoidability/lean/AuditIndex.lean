import Lean.Replay

/-!
Recheck the logical declarations from each local module over a clean
Init and Std environment. This diagnostic is never imported into a proof. The
transitive audit walks the bodies and the types, both before and after
the replay.
-/

open Lean

private def checkDependencies (env : Environment) (root : Name) : IO Unit := do
  let some (.thmInfo _) := env.toKernelEnv.find? root
    | throw (IO.userError s!"expected a theorem declaration for {root}")
  let mut toVisit := [root]
  let mut checked : NameSet := {}
  let mut leaves : NameSet := {}
  while !toVisit.isEmpty do
    let n :: tail := toVisit | break
    toVisit := tail
    if checked.contains n then continue
    checked := checked.insert n
    let some info := env.toKernelEnv.find? n | throw (IO.userError s!"missing dependency {n} of {root}")
    if info.isUnsafe || info.isPartial then
      throw (IO.userError s!"unsafe or partial dependency {n} of {root}")
    match info with
    | .axiomInfo _ =>
      if ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw (IO.userError s!"unexpected axiom {n} under {root}")
      leaves := leaves.insert n
    | _ => pure ()
    for d in info.getUsedConstantsAsSet do
      unless checked.contains d do
        toVisit := d :: toVisit
  IO.println s!"{root} depends on {leaves.toList}"

private abbrev Group := Name × Std.HashMap Name ConstantInfo

/-- Compare all logical fields. Structural expression equality includes
binder names and annotations as well as types and bodies. -/
private def same (x y : ConstantInfo) : Bool :=
  x.name == y.name && x.levelParams == y.levelParams && x.type.equal y.type &&
  match x,y with
  | .thmInfo a, .thmInfo b => a == b && a.value.equal b.value
  | .defnInfo a, .defnInfo b => a == b && a.value.equal b.value
  | .opaqueInfo a, .opaqueInfo b => a == b && a.value.equal b.value
  | .inductInfo a, .inductInfo b =>
    a.numParams == b.numParams && a.numIndices == b.numIndices &&
    a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
    a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b =>
    a == b && (a.rules.zip b.rules).all (fun (u,v) => u.rhs.equal v.rhs)
  | _,_ => false

private def readChecked (env : Environment) (n : Name) (input : ConstantInfo) :
    IO ConstantInfo := do
  let some c := env.toKernelEnv.find? n
    | throw (IO.userError s!"missing checked declaration {n}")
  unless n == c.name && same c input do
    throw (IO.userError s!"changed declaration {n}")
  return c

private def compareGroups (env : Environment) (groups : Array Group) : IO Unit := do
  for (_,batch) in groups do
    for (n,ci) in batch do
      discard <| readChecked env n ci

private def recheck (base : Environment) (groups : Array Group) : IO Environment := do
  let mut verified := base
  for (mod,batch) in groups do
    (← IO.getStdout).putStr s!"Replaying {mod} ({batch.size} declarations)\n"
    (← IO.getStdout).flush
    let checked ← verified.replay batch
    -- Lean's elaborator keeps a private-name index scoped to one module.
    -- Pass only the verified kernel state across each module boundary.
    verified := Environment.ofKernelEnv checked.toKernelEnv
    for (n,ci) in batch do
      discard <| readChecked verified n ci
  return verified

/-- Take each checked logical declaration from the replayed kernel.
The input objects serve only for comparisons. No original local module
data, compiler entries or extension state are passed on. -/
private def appendChecked (start : ImportState) (checked : Environment)
    (groups : Array Group) : IO ImportState := do
  let mut state := start
  for (mod,batch) in groups do
    let mut entries : Array ConstantInfo := #[]
    for (n,ci) in batch do
      entries := entries.push (← readChecked checked n ci)
    let data : ModuleData := {
      imports := #[]
      constNames := entries.map (·.name)
      constants := entries
      extraConstNames := #[]
      entries := #[]
    }
    state := {state with
      moduleNames := state.moduleNames.push mod
      moduleData := state.moduleData.push data
    }
  return state

/-- Independently recheck source and binary certificate modules over
the same immutable, already rechecked core. Both kernel checks finish
before the join. The four final modules are replayed only afterwards. -/
private def pairedReplay (standard : Environment) (groups : Array Group)
    (top : Name) (parallel : Bool) : IO Environment := do
  let mut common : Array Group := #[]
  let mut source : Array Group := #[]
  let mut binary : Array Group := #[]
  let mut last : Array Group := #[]
  for entry in groups do
    let mod := entry.1
    if mod == top || [`VerifySource, `VerifyBinary, `IndexTwo].contains mod then
      last := last.push entry
    else if mod.toString.startsWith "Checks.Source" then
      source := source.push entry
    else if mod.toString.startsWith "Checks.Binary" then
      binary := binary.push entry
    else
      common := common.push entry
  if source.isEmpty || binary.isEmpty || last.isEmpty then
    throw (IO.userError "missing a component of paired replay")
  let core ← recheck standard common
  let (left,right) ← if parallel then do
    let work ← IO.asTask (recheck core source) (prio := Task.Priority.dedicated)
    let right ← recheck core binary
    let left ← IO.ofExcept work.get
    pure (left,right)
  else do
    let left ← recheck core source
    let right ← recheck core binary
    pure (left,right)
  compareGroups left common
  compareGroups right common
  -- Start with the same pristine standard library. All added logical
  -- constants come from one of the three verified kernel environments.
  let initial : ImportState := {
    moduleNames := standard.header.moduleNames
    moduleData := standard.header.moduleData
    regions := standard.header.regions
  }
  let state ← appendChecked initial core common
  let state ← appendChecked state left source
  let state ← appendChecked state right binary
  let joined ← withImporting <| finalizeImport state standard.header.imports {} 0 false false
  compareGroups joined common
  compareGroups joined source
  compareGroups joined binary
  IO.println "Both kernel branches and their shared declarations match exactly."
  return ← recheck joined last

def main (args : List String) : IO Unit := do
  let paired := args.head? == some "paired" || args.head? == some "serial-join"
  let parallel := args.head? == some "paired"
  let args := if paired then args.drop 1 else args
  let top :: roots := args | throw (IO.userError "expected a module and at least one theorem")
  if roots.isEmpty then throw (IO.userError "empty theorem list")
  initSearchPath (← findSysroot)
  let standard ← importModules #[{module := `Init},{module := `Std}] {}
  -- Include the separate control tests in the full replay.
  let modules : Array Import :=
    if top == "AcceptanceIndex" then #[{module := top.toName},{module := `Controls}]
    else #[{module := top.toName}]
  let imported ← importModules modules {}
  let mut batches : Array (Name × Std.HashMap Name ConstantInfo) := #[]
  let mut names : NameSet := {}
  let mut nonlogical := 0
  let mut expected := 0
  for mod in imported.header.moduleNames, data in imported.header.moduleData do
    if standard.header.moduleNames.contains mod then continue
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for decl in data.constants do
      if (standard.toKernelEnv.find? decl.name).isSome then
        throw (IO.userError s!"{mod} shadows standard declaration {decl.name}")
      -- Lean 4.19 may represent compiler specializations as unsafe
      -- axiom declarations. Exclude unsafe and partial implementations
      -- entirely. A logical dependency on one must fail.
      if decl.isUnsafe || decl.isPartial then
        nonlogical := nonlogical + 1
        continue
      if let .axiomInfo _ := decl then
        throw (IO.userError s!"local axiom {decl.name} in {mod}")
      -- Two files may emit the same equation lemma for a definition
      -- in a common import. Compare every copy, including the first,
      -- with the actual declaration that the kernel sees. Replay it once.
      let some canonical := imported.toKernelEnv.find? decl.name
        | throw (IO.userError s!"missing logical declaration {decl.name} in {mod}")
      unless same canonical decl do
        throw (IO.userError s!"conflicting logical declaration {decl.name} in {mod}")
      if names.contains decl.name then continue
      names := names.insert decl.name
      batch := batch.insert decl.name decl
    batches := batches.push (mod,batch)
    expected := expected + batch.size
  IO.println s!"{batches.size} local modules, {nonlogical} nonlogical implementations excluded"
  for root in roots do
    unless names.contains root.toName do throw (IO.userError s!"no local theorem named {root}")
    checkDependencies imported root.toName
  IO.println s!"Rechecking {expected} local declarations over Init and Std"
  (← IO.getStdout).flush
  let verified ← if paired then pairedReplay standard batches top.toName parallel
                 else recheck standard batches
  compareGroups verified batches
  for root in roots do
    checkDependencies verified root.toName
  IO.println "Kernel replay and transitive axiom checks passed."
