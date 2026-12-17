import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Collect the logical dependencies of the project proof, then check them
with Lean 4.19's kernel starting from an empty environment. Neither this
module nor its starting environment imports the mathematical development.
-/

open Lean

def projectModules : Array Name :=
  #[`AffineRank, `BitColumns, `MaskVerifier, `QuotientCriterion, `OrbitPairParity,
    `PlaneReduction, `PolarForm, `PathLifts, `MaskSoundness, `CertificateData,
    `PrintedTable, `Fivefold, `CertificateReplay, `ExponentObstruction,
    `Counterexample, `PairMaximum, `MinimalExponent, `ShortPowers, `Acceptance]

def targets : Array Name :=
  #[`BitColumns.Example.replay, `BitColumns.Example.detects_missing_potentials,
    `BitColumns.valid_at, `Kourovka2049.cost_table,
    `Kourovka2049.cost_rotate, `Kourovka2049.certificate,
    `BitColumns.Printed.scalar_agrees, `BitColumns.Printed.correction_agrees,
    `Kourovka2049.headline, `Kourovka2049.negative, `no_full_exponent_pair,
    `exponent_240_counterexample, `no_internal_witness,
    `Kourovka2049.mixed_pair_exponent, `exact_pair_maximum,
    `Kourovka2049.minimal_exponent_example, `minimal_group_of_rank_three,
    `Kourovka2049.eighth_translation, `Kourovka2049.order_sixteen_iff]

def permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def note (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def audit (env : Environment) (name : Name) : IO Unit := do
  let some (.thmInfo _) := env.toKernelEnv.find? name
    | throw <| IO.userError s!"Missing theorem {name}"
  let (_, result) := ((CollectAxioms.collect name).run env).run {}
  for ax in result.axioms do
    unless permitted.contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax} in {name}"
  note s!"{name} uses {result.axioms}"

/-- Start from every safe project declaration. Compiler-generated
unsafe and partial declarations are never proof rules. If a safe declaration
were to require one, the closure check below would reject it. -/
def roots : IO (List Name) := do
  let mut names := targets.toList
  for m in projectModules do
    let (part, _) ← readModuleData (← findOLean m)
    for dep in part.imports do
      unless projectModules.contains dep.module ||
          #[`Init,`Std,`Lean,`Mathlib].contains dep.module.getRoot do
        throw <| IO.userError s!"Unexpected import {dep.module} in {m}"
    let mut count := 0
    for ci in part.constants do
      unless ci.isUnsafe || ci.isPartial do
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Local axiom in {m}: {ci.name}"
        count := count + 1
        names := ci.name :: names
    if count == 0 then throw <| IO.userError s!"Empty module {m}"
  return names

def closure (env : Environment) (names : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := names
  let mut selected : Std.HashMap Name ConstantInfo := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if selected.contains n then continue
    let some ci := env.toKernelEnv.find? n
      | throw <| IO.userError s!"Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial dependency {n}"
    selected := selected.insert n ci
    match ci with
    | .axiomInfo _ =>
      unless permitted.contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
    | .inductInfo val => todo := val.all ++ todo
    | .ctorInfo val => todo := val.induct :: todo
    | _ => pure ()
    for dep in ci.getUsedConstantsAsSet do
      if !selected.contains dep then todo := dep :: todo
  return selected

def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- The imported environment is a source of declarations only.
  let source ← importModules #[{module := `Acceptance}] {} 0
  let names ← roots
  let selected ← closure source names
  let mods := source.header.moduleNames
  let mut groups : Array (Std.HashMap Name ConstantInfo) := Array.replicate mods.size {}
  for (name, ci) in selected do
    let some idx := source.getModuleIdxFor? name
      | throw <| IO.userError s!"Unknown module for {name}"
    groups := groups.modify idx.toNat (fun block => block.insert name ci)
  note s!"Checking {selected.size} declarations from an empty kernel environment"
  let mut env ← mkEmptyEnvironment
  let mut total := 0
  let mut localCount := 0
  for m in mods, block in groups do
    if block.isEmpty then continue
    -- Retain only the checked kernel state between modules. In Lean 4.19
    -- the elaborator's per-module asynchronous index would otherwise
    -- merge private names from different modules.
    if projectModules.contains m then
      note s!"Replaying {m} ({block.size} declarations)"
      localCount := localCount + block.size
    let checked ← env.replay block
    env := Environment.ofKernelEnv checked.toKernelEnv
    total := total + block.size
  if total != selected.size then
    throw <| IO.userError "Incomplete replay"
  for (n, _) in selected do
    unless (env.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"Declaration missing after replay: {n}"
  note s!"Kernel replay passed for {localCount} local and {total-localCount} library declarations"
  for n in targets do audit env n
