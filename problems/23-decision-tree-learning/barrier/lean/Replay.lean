import Lean.Replay
import Lean.Util.Path

/-!
Check the local declarations again with Lean 4.19's kernel. The only
modules imported into the base environment are the external dependencies.
Read the project files as data. Check the replayed environment for the
requested theorem names, rejecting missing modules and any new axiom in the safe fragment.
-/

open Lean

private def targets : List Name := [
  `UniformBarrier.Game.uniform_reduction,
  `UniformBarrier.System.extract,
  `UniformBarrier.System.no_result,
  `UniformBarrier.System.mem_search,
  `UniformBarrier.System.found_iff,
  `UniformBarrier.System.clean_iff,
  `UniformBarrier.Tree.reps_count,
  `UniformBarrier.Tree.reps_cover,
  `UniformBarrier.Game.validate_public,
  `UniformBarrier.Game.fresh_tables,
  `UniformBarrier.Game.all_tables,
  `UniformBarrier.Game.explicit_gap,
  `UniformBarrier.Public.properties,
  `UniformBarrier.System.check_eq,
  `UniformBarrier.Game.large_decision,
  `UniformBarrier.Bounds.scaling,
  `UniformBarrier.Game.fair_decision,
  `UniformBarrier.Game.decision,
  `UniformBarrier.Coins.multiplicity,
  `UniformBarrier.Validation.accept_yes,
  `UniformBarrier.Validation.accept_no,
  `UniformBarrier.Game.sampled_gap,
  `UniformBarrier.Game.sample_good,
  `UniformBarrier.Sampling.many,
  `UniformBarrier.Game.balanced_gap,
  `UniformBarrier.Game.reduction,
  `UniformBarrier.realization,
  `UniformBarrier.shallow_certificate,
  `UniformBarrier.DenseOne.reject,
  `UniformBarrier.padded_lower
]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo : List Name := [`Barrier]
  let mut seen : List Name := []
  let mut deps : Array Import := #[]
  let mut items : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  while !todo.isEmpty do
    let mod := todo.head!
    todo := todo.tail!
    if seen.contains mod then continue
    seen := mod :: seen
    let (data, _) ← readModuleData (← findOLean mod)
    for i in data.imports do
      if (`Barrier).isPrefixOf i.module then
        todo := i.module :: todo
      else if !(deps.any fun j => i.module == j.module) then
        deps := deps.push i
    for ci in data.constants do
      -- Lean also stores unsafe runtime helpers (including compiler-only
      -- extern stubs) in OLean files. The kernel replay checks safe
      -- declarations in their absence, so cannot rely on such helpers.
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
      else
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Unexpected project axiom {ci.name}"
        if items.contains ci.name then
          throw <| IO.userError s!"Duplicate declaration {ci.name}"
        items := items.insert ci.name ci
  let base ← importModules deps {} (trustLevel := 0)
  for mod in seen do
    if (base.getModuleIdx? mod).isSome then
      throw <| IO.userError s!"Already imported {mod}"
  for name in targets do
    unless items.contains name && !base.contains name do
      throw <| IO.userError s!"Missing or previously imported target {name}"
  let fresh ← base.replay items
  for name in targets do
    let some (.thmInfo _) := fresh.find? name
      | throw <| IO.userError s!"Missing replayed theorem {name}"
    IO.println s!"Replayed {name}"
  IO.println s!"Replayed {items.size} safe declarations from {seen.length} project modules"
  IO.println s!"Excluded {skipped} unsafe or partial compiler declarations"
