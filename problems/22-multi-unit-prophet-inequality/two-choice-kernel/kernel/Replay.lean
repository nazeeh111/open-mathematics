import Lean.Replay
import Lean.Util.CollectAxioms

/-! Recheck the two-choice development in dependency order.
    Import Mathlib normally. Read project objects as data and replay
    their mathematical declarations, one module at a time. -/
open Lean

namespace TwoChoiceReplay

def failCheck (s : String) : IO α := throw (IO.userError s)

def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

structure Item where
  name : Name
  objectFile : System.FilePath
  imports : Array Name

def parse (s : String) : IO Item := do
  match s.splitOn "\t" with
  | [nm, path, parents] =>
    if !nm.startsWith "Prophet58." && nm != "PairGoal" then
      failCheck s!"unexpected project name {nm}"
    let names := (parents.splitOn " ").filter (· != "")
    return ⟨nm.toName, path, (names.map String.toName).toArray⟩
  | _ => failCheck "invalid manifest"

def projectFile (item : Item) : IO ModuleData := do
  let (data, _) ← readModuleData item.objectFile
  let parents := data.imports.filterMap fun dep =>
    if dep.module == "Init".toName then none else some dep.module
  if parents != item.imports then
    failCheck s!"import mismatch at {item.name}, expected {item.imports}, got {parents}"
  return data

def plan (items : Array Item) : IO (Array Import) := do
  let mut seen : NameSet := {}
  let mut external : NameSet := {}
  for item in items do
    if seen.contains item.name then failCheck s!"repeated module {item.name}"
    for parent in item.imports do
      if parent.getRoot.toString == "Mathlib" then
        external := external.insert parent
      else if !seen.contains parent then
        failCheck s!"missing earlier dependency {parent} of {item.name}"
    seen := seen.insert item.name
  unless items.size == 117 && (items.back?.map (·.name)) == some "PairGoal".toName &&
      seen.contains "Prophet58.PairComplete".toName && external.toList.length == 31 do
    failCheck "incomplete two-choice closure"
  return external.toList.toArray.map fun n => { module := n }

def requireTheorems (name : Name) : List String :=
  match name.toString with
  | "Prophet58.PairComplete" =>
    ["two_choice", "two_decreasing", "two_requested", "two_seeded", "two_limit"].map
      ("Prophet58.IID." ++ ·)
  | "Prophet58.BandData" => ["Prophet58.Band.checked"]
  | "PairGoal" => ["Prophet58.IID.direct_drop", "Prophet58.IID.direct_eq",
                   "Prophet58.IID.strict_original", "Prophet58.IID.separate_seeds"]
  | _ => []

structure Run where
  env : Environment
  traceState : CollectAxioms.State := {}
  freshCount : Nat := 0
  repeated : Nat := 0
  skipped : Nat := 0
  endpoints : Nat := 0
  unsafeAxioms : Nat := 0

def checkOne (state : Run) (item : Item) : IO Run := do
  let data ← projectFile item
  let mut skipped := state.skipped
  let mut unsafeAxioms := state.unsafeAxioms
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut other := #[]
  -- Earlier modules live in the checked kernel table, even when the
  -- elaborator has no pending entry for their private names.
  for ci in data.constants do
    -- Reserve the namespace used by the independent duplicate checks,
    -- including for modules encountered after such a check.
    if ci.name.getRoot == "TwoChoiceReplay".toName then
      failCheck s!"reserved name {ci.name}"
    -- No project axiom is imported. A compiled object can contain
    -- unsafe declarations for specialization. Count these separately.
    if let .axiomInfo a := ci then
      unless a.isUnsafe do failCheck s!"project axiom {ci.name}"
      unsafeAxioms := unsafeAxioms + 1
    if ci.isUnsafe || ci.isPartial then
      skipped := skipped + 1
      continue
    if let some old := fresh[ci.name]? <|> state.env.toKernelEnv.find? ci.name then
      match ci, old with
      | .thmInfo v, .thmInfo u =>
        unless v.type == u.type && v.levelParams == u.levelParams && v.all == u.all do
          failCheck s!"conflicting theorem {ci.name}"
        other := other.push v
      | _, _ => failCheck s!"duplicate constant {ci.name}"
    else
      if state.traceState.visited.contains ci.name then
        failCheck s!"unexpected previously visited name {ci.name}"
      fresh := fresh.insert ci.name ci
  let mut endpoints := state.endpoints
  for target in requireTheorems item.name do
    unless (fresh[target.toName]?).any (fun c => c.isTheorem) do
      failCheck s!"theorem missing in {item.name}: {target}"
    endpoints := endpoints + 1
  let env ← Environment.replay fresh state.env
  let mut deps := state.traceState
  for (n, ci) in fresh.toList do
    let some found := env.toKernelEnv.find? n | failCheck s!"missing after replay {n}"
    unless found.type == ci.type && found.levelParams == ci.levelParams do
      failCheck s!"changed type {n}"
    let (_, t) := ((CollectAxioms.collect n).run env).run deps
    deps := t
  -- Check every additional proof body under a temporary name, retaining
  -- the original statement. These names never enter the next module.
  let mut repeated := state.repeated
  for v in other do
    let tmp := Name.num "TwoChoiceReplay.duplicate".toName repeated
    if deps.visited.contains tmp || (env.toKernelEnv.find? tmp).isSome then failCheck "name collision"
    let decl := Declaration.thmDecl {v with name := tmp, all := [tmp]}
    let .ok ext := env.addDeclCore 0 decl (cancelTk? := none)
      | failCheck s!"kernel rejected additional proof of {v.name}"
    let (_, t) := ((CollectAxioms.collect tmp).run ext).run deps
    deps := t
    repeated := repeated + 1
  for n in deps.axioms do
    unless ["propext", "Classical.choice", "Quot.sound"].contains n.toString do
      failCheck s!"unexpected axiom {n}"
  -- Private match auxiliaries in different modules can share the same
  -- unqualified name. Keep the entire checked kernel environment and
  -- start a fresh elaborator name table at each module boundary.
  let next := Environment.ofKernelEnv env.toKernelEnv
  return ⟨next, deps, state.freshCount + fresh.size, repeated, skipped, endpoints, unsafeAxioms⟩

def check (items : Array Item) (imports : Array Import) : IO Unit := do
  initSearchPath (← findSysroot)
  let (_, s) ← (importModulesCore imports).run
  for name in s.moduleNames do
    if name.getRoot.toString == "Prophet58" || name.toString == "PairGoal" then
      failCheck s!"project module in trusted imports {name}"
  let base ← finalizeImport s imports {} 0 false false
  progress s!"Trusted external modules {s.moduleNames.size}"
  let mut state : Run := { env := base }
  let mut i := 0
  for item in items do
    state ← checkOne state item
    i := i + 1
    if i % 20 == 0 || item.name.toString.startsWith "Prophet58.BandData" ||
        !(requireTheorems item.name).isEmpty then
      progress s!"Checked {i}/{items.size} through {item.name}"
    for n in requireTheorems item.name do
      progress s!"Accepted {n}"
  unless state.endpoints == 10 && state.freshCount > 0 do
    failCheck "missing conclusions"
  progress s!"Checked {state.freshCount} distinct declarations and {state.repeated} additional proofs"
  progress s!"Skipped {state.skipped} unsafe or partial implementation entries"
  progress s!"Of these, {state.unsafeAxioms} were marked as unsafe axioms"
  for n in state.traceState.visited do
    if n.getRoot != "TwoChoiceReplay".toName then
      let some c := state.env.toKernelEnv.find? n | failCheck s!"unresolved dependency {n}"
      if c.isUnsafe || c.isPartial then failCheck s!"nonlogical dependency {n}"
  progress s!"Axioms {state.traceState.axioms}"
  progress "Two-choice kernel replay passed"

end TwoChoiceReplay

open TwoChoiceReplay

def main (args : List String) : IO Unit := do
  let [mode, path] := args | failCheck "use inventory or replay with a module manifest"
  let lines ← IO.FS.lines path
  let items ← lines.mapM parse
  let imports ← plan items
  match mode with
  | "inventory" =>
    for item in items do
      let _ ← projectFile item
    progress "All 117 objects have the expected direct imports"
  | "replay" => check items imports
  | _ => failCheck "unknown mode"
