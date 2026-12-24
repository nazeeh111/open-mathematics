import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Recheck the imported project declarations against a fresh environment
containing only the external imports. This is an additional check with
Lean's own kernel.
-/
open Lean

private def mine (n : Name) : Bool := (`Cubic).isPrefixOf n || n == `Acceptance || n == `Examples

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (root, targets) ← match args with
    | ["basis"] => pure (`Examples, #[`Cubic.of_orthogonal, `Cubic.uniform_bounds,
        `Cubic.calibration, `Cubic.quantitative_of_diagonal, `Cubic.Rate.converse,
        `Cubic.Irregular.rank_three, `Cubic.Irregular.one_positive, `Cubic.Irregular.real_reversal,
        `Cubic.Irregular.excess, `Cubic.Examples.wrong_inertia, `Cubic.Irregular.scaled_input,
        `Cubic.Irregular.normalized_graph, `Cubic.Irregular.sign_change])
    | [] => pure (`Acceptance, #[`cubic_check, `Cubic.biclique_max, `Cubic.stability_bound,
        `Cubic.equality_iff, `Cubic.unordered_bound, `Cubic.mathlib_bound,
        `unordered_check, `mathlib_check, `triangle_check, `stability_check, `equality_check,
        `wheel_check, `induction_check, `Cubic.kappa_bounds, `Cubic.quantitative_bound,
        `Cubic.rate_converse, `Cubic.Irregular.obstruction, `rate_check, `irregular_check,
        `same_matrix_check, `empty_check, `mechanism_check, `Cubic.Irregular.trace_nonnegative,
        `Cubic.Irregular.original_degrees, `Cubic.Irregular.normalized_mixed])
    | _ => throw <| IO.userError "Expected no argument or basis"
  let full ← importModules #[{module := root}] {}
  let mut deps := #[]
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut normalized : Std.HashMap Name Name := {}
  let mut repeats := 0
  let mut modules := 0
  for i in [:full.header.moduleNames.size] do
    let name := full.header.moduleNames[i]!
    if !mine name then continue
    modules := modules + 1
    let data := full.header.moduleData[i]!
    for imp in data.imports do
      if !mine imp.module && !deps.contains imp.module then
        deps := deps.push imp.module
    for info in data.constants do
      if info.isAxiom then throw <| IO.userError s!"Project axiom {info.name}"
      if info.isUnsafe || info.isPartial then
        throw <| IO.userError s!"Unexpected non-kernel declaration {info.name}"
      let key := privateToUserName info.name
      if let some prev := normalized[key]? then
        unless info.name == prev do
          throw <| IO.userError s!"Private name collision between {prev} and {info.name}"
      normalized := normalized.insert key info.name
      if let some prev := batch[info.name]? then
        -- Separate modules can generate the same equation theorem.
        unless (prev matches .thmInfo _) && (info matches .thmInfo _) &&
            prev.levelParams == info.levelParams && prev.type == info.type &&
            prev.value? == info.value? do
          throw <| IO.userError s!"Conflicting instances of {info.name}"
        repeats := repeats + 1
      batch := batch.insert info.name info
  let base ← importModules (deps.map fun name => {module := name}) {}
  if base.header.moduleNames.any mine then throw <| IO.userError "Project imported into base"
  for target in targets do
    unless (batch.get? target) matches some (.thmInfo _) do
      throw <| IO.userError s!"Missing theorem {target}"
  let checked ← Environment.replay batch base
  let mut st : CollectAxioms.State := {}
  let mut count := 0
  for (n,ci) in batch do
    unless checked.contains n do throw <| IO.userError s!"Missing replayed declaration {n}"
    if ci matches .thmInfo _ then
      count := count + 1
      st := (((CollectAxioms.collect n).run checked).run st).2
  for ax in st.axioms do
    if ![ `propext, `Classical.choice, `Quot.sound ].contains ax then
      throw <| IO.userError s!"Unexpected axiom {ax}"
  IO.println s!"Kernel replay passed for {root} including {targets}"
  IO.println s!"{modules} modules, {batch.size} safe declarations, {count} theorems"
  IO.println s!"Repeated equations checked for identical types and proofs: {repeats}"
  IO.println "No project axioms, unsafe declarations or partial declarations"
  IO.println s!"Transitive axioms over project theorems: {st.axioms}"
