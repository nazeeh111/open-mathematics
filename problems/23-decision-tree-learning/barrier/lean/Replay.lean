import Lean.Replay
import Lean.Util.CollectAxioms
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

private def directTargets : List Name := [
  `Direct.Slots.unambiguous,
  `Direct.Slots.room,
  `Direct.Slots.propose,
  `Direct.Slots.force_signals,
  `Direct.Slots.force_mass,
  `Direct.Pivots.expose_many,
  `Direct.Pivots.refine_affine,
  `Direct.Pivots.exceptional,
  `Direct.Pivots.refine_bound,
  `Direct.Rankings.heavy,
  `Direct.Rankings.order,
  `Direct.Rankings.permutation,
  `Direct.Rankings.short,
  `Direct.Batch.only_one,
  `Direct.Batch.force_owner,
  `Direct.Batch.charge_size,
  `Direct.Batch.realized,
  `Direct.Normal.near,
  `Direct.Normal.overlap,
  `Direct.Normal.charge,
  `Direct.Normal.bound,
  `Direct.Normal.wide_mass,
  `Direct.Normal.pure_box,
  `Direct.Normal.realize_box,
  `Direct.Normal.slice_mass,
  `Direct.Normal.bit_bound,
  `Direct.Normal.capture,
  `Direct.Normal.Program.request_bound,
  `Direct.Normal.Program.same_history,
  `Direct.Normal.Program.bounded,
  `Direct.Normal.count_checks,
  `Direct.Normal.probability,
  `Direct.Normal.valid,
  `Direct.Normal.from_scale,
  `Direct.Normal.project_search,
  `Direct.Normal.uniform,
  `Direct.Parity.character,
  `Direct.Parity.uniform_rank,
  `Direct.Parity.compress,
  `Direct.Tensor.closed,
  `Direct.Tensor.build,
  `Direct.Parity.setup,
  `Direct.Parity.checks,
  `Direct.Parity.predict_all,
  `Direct.Parity.joint_witness,
  `Direct.Constraints.passes,
  `Direct.Constraints.candidates,
  `Direct.Constraints.Plan.bad,
  `Direct.Constraints.Plan.prepare,
  `Direct.Constraints.Plan.small_tree,
  `Direct.Constraints.Plan.extract,
  `Direct.Constraints.Plan.adaptive,
  `Direct.Constraints.system,
  `Direct.Constraints.data,
  `Direct.Constraints.finite,
  `Direct.Primes.highest,
  `Direct.Primes.origin,
  `Direct.Primes.force_group,
  `Direct.Primes.split_loss,
  `Direct.Primes.Price.cheap,
  `Direct.Primes.Price.prices,
  `Direct.Primes.choose_prices,
  `Direct.Primes.Prices.covered,
  `Direct.Primes.earlier_pins,
  `Direct.Primes.zero_total,
  `Direct.Primes.exterior,
  `Direct.Primes.Ledger.sum,
  `Direct.Primes.sharp,
  `Direct.Primes.weighted,
  `Direct.Primes.count_sharp,
  `Direct.Primes.Grid.many,
  `Direct.Primes.Flow.short_rules,
  `Direct.Primes.Flow.signed_rule,
  `Direct.Primes.Flow.fine,
  `Direct.Primes.Flow.rough,
  `Direct.Primes.Flow.Rule.then_safe,
  `Direct.Primes.Flow.Plan.balance,
  `Direct.Primes.Flow.Plan.account,
  `Direct.Primes.Flow.Plan.breadth,
  `Direct.Primes.Flow.Plan.reach,
  `Direct.Primes.Flow.support,
  `Direct.Primes.Flow.send_cost,
  `Direct.Primes.Flow.survive,
  `Direct.Primes.Flow.listed,
  `Direct.Primes.Flow.equal_search,
  `Direct.Primes.Flow.fanout,
  `Direct.Primes.Flow.update_limit,
  `Direct.Primes.Depth.prefix_estimate,
  `Direct.Primes.Depth.weighted,
  `Direct.Primes.Depth.count,
  `Direct.Primes.Depth.Address.many,
  `Direct.Primes.Depth.remainder,
  `Direct.Primes.Depth.price_group,
  `Direct.Primes.Depth.partial_cover,
  `Direct.Primes.Depth.upper,
  `Direct.Primes.Depth.one_label,
  `Direct.Primes.Depth.Selector.combined_prime,
  `Direct.Primes.Depth.Selector.pay_pair,
  `Direct.Primes.Depth.Selector.optimal,
  `Direct.Primes.Depth.Point.incidences,
  `Direct.Primes.Depth.Point.point_bound,
  `Direct.Primes.Depth.Point.attains,
  `Direct.Primes.Depth.Point.mean,
  `Direct.Primes.Depth.Point.strict,
  `Direct.Primes.Depth.Point.small_input,
  `Direct.Stability.all_inputs,
  `Direct.Stability.weight_split,
  `Direct.Stability.tails,
  `Direct.Stability.minimum,
  `Direct.Stability.shift_cost,
  `Direct.Stability.move,
  `Direct.Stability.recognized,
  `Direct.Stability.compile,
  `Direct.Stability.find_prefix,
  `Direct.Stability.select_sound,
  `Direct.Stability.select_success,
  `Direct.Stability.leaf_safe,
  `Direct.Stability.free_safe,
  `Direct.Stability.free_success,
  `Direct.Stability.pin_rule,
  `Direct.Stability.blind,
  `Direct.Stability.first,
  `Direct.Stability.force_prefix,
  `Direct.Stability.middle_safe,
  `Direct.Stability.middle_success,
  `Direct.Stability.build_safe,
  `Direct.Stability.build_success,
  `Direct.Stability.finish,
  `Direct.Stability.minimum_learn,
  `Direct.Stability.total_learn,
  `Direct.Stability.contained,
  `Direct.Stability.sum_need,
  `Direct.Stability.fits,
  `Direct.Stability.short,
  `Direct.Stability.enough,
  `Direct.Stability.local_success,
  `Direct.Stability.pick,
  `Direct.Stability.add_bit,
  `Direct.Stability.pin_extend,
  `Direct.Stability.opp,
  `Direct.Stability.same_neg,
  `Direct.Stability.from_child,
  `Direct.Stability.other_step,
  `Direct.Stability.swap,
  `Direct.Stability.triangle,
  `Direct.Stability.split_mass,
  `Direct.Stability.split_root,
  `Direct.Stability.step_flip,
  `Direct.Stability.zero_root,
  `Direct.Stability.branch,
  `Direct.Stability.stable,
  `Direct.Stability.apart,
  `Direct.Stability.unique,
  `Direct.Stability.answers,
  `Direct.Stability.redirect_cost,
  `Direct.Stability.ham_card,
  `Direct.Stability.freeze,
  `Direct.Stability.loss,
  `Direct.Storage.Invariant.paid,
  `Direct.Storage.Invariant.step,
  `Direct.Storage.stops,
  `Direct.Storage.close,
  `Direct.Storage.cost_in,
  `Direct.Storage.blocked,
  `Direct.Storage.pivot,
  `Direct.Storage.fill,
  `Direct.Storage.prescribe,
  `Direct.Storage.equal_fibers,
  `Direct.Storage.sense,
  `Direct.Storage.levels,
  `Direct.Storage.ceiling_influence,
  `Direct.Overlap.witness_product,
  `Direct.Overlap.Model.realize,
  `Direct.Overlap.Model.small,
  `Direct.Overlap.count_solo,
  `Direct.Overlap.collision_step,
  `Direct.Overlap.isolate,
  `Direct.Overlap.peak,
  `Direct.Overlap.rate_ratio,
  `Direct.Overlap.geometric_rate,
  `Direct.Overlap.Model.scaled,
  `Direct.Overlap.Model.optimized,
  `Direct.Overlap.Model.cap,
  `Direct.Overlap.ambient,
  `Direct.Overlap.ambient_tight,
  `Direct.Overlap.sum_credits,
  `Direct.Overlap.preserved,
  `Direct.Overlap.unique_credit,
  `Direct.Overlap.one_color,
  `Direct.Overlap.Model.blocks,
  `Direct.Overlap.delta_fixed,
  `Direct.Overlap.full_block,
  `Direct.Overlap.History.more,
  `Direct.Overlap.max_depth,
  `Direct.Overlap.builds,
  `Direct.Overlap.success,
  `Direct.Overlap.reads_build,
  `Direct.Overlap.Model.limit,
  `Direct.Overlap.learn_hidden,
  `Direct.Primes.kraft,
  `Direct.Primes.crossing,
  `Direct.Primes.count,
  `Direct.Primes.search_size,
  `Direct.Primes.complete,
  `Direct.Primes.exact_patterns,
  `Direct.Primes.catalogue_kraft,
  `Direct.Primes.learned,
  `Direct.Windows.joint,
  `Direct.Windows.spare_row,
  `Direct.Windows.Forcing.sheltered_rare,
  `Direct.Windows.mass_liftOn,
  `Direct.Windows.clause_thickness,
  `Direct.Windows.robust_margin,
  `Direct.Windows.arc_size,
  `Direct.Windows.pack,
  `Direct.Windows.robust,
  `Direct.Windows.inspect_same,
  `Direct.Windows.dense,
  `Direct.Windows.price_union,
  `Direct.Windows.spill,
  `Direct.Windows.unique_winner,
  `Direct.Windows.same_trace,
  `Direct.Windows.no_spill,
  `Direct.Windows.Certificate.form,
  `Direct.Windows.Certificate.integral,
  `Direct.Windows.balance_switch,
  `Direct.Windows.graph_thickness,
  `Direct.Windows.force_inside,
  `Direct.Windows.hard_zeros,
  `Direct.Windows.separation,
  `Direct.Oracle.nonadaptive,
  `Direct.Oracle.compiles,
  `Direct.Oracle.class_bound,
  `Direct.Oracle.separates,
  `Direct.Oracle.slots,
  `Direct.Oracle.name_exists,
  `Direct.Oracle.hidden_formula,
  `Direct.Oracle.exact_oracle,
  `Direct.Oracle.learn_reads,
  `Direct.Oracle.obtain_block,
  `Direct.Oracle.drop,
  `Direct.Oracle.reliable,
  `Direct.Oracle.learn_disjoint,
  `Direct.Oracle.formula_bounds,
  `Direct.Oracle.weight,
  `Direct.Oracle.scan,
  `Direct.uniform_search,
  `Direct.uniform_interactive,
  `Direct.uniform_cnf,
  `Direct.uniform_rate,
  `Direct.Chain.range_bound,
  `Direct.Chain.fits_eventually,
  `Direct.Chain.numbering,
  `Direct.Chain.recover,
  `Direct.Chain.fiber,
  `Direct.Chain.project,
  `Direct.Chain.lift,
  `Direct.Chain.few,
  `Direct.Chain.price,
  `Direct.Chain.scale_length,
  `Direct.Chain.transfer,
  `Direct.Dialogue.request_bound,
  `Direct.Dialogue.same_history,
  `Direct.Parameters.interactive_of_works,
  `Direct.make_code,
  `Direct.calibrate,
  `Direct.Numeric.margins,
  `Direct.Numeric.time_bound,
  `Direct.Numeric.schedule_sizes,
  `Direct.Numeric.fourth_power,
  `Direct.Parameters.following,
  `Direct.Parameters.fair_search,
  `Direct.Parameters.Protocol.no_false_witness,
  `Direct.Parameters.Protocol.search_success,
  `Direct.Parameters.Protocol.candidates_count,
  `Direct.Parameters.Protocol.realizes,
  `Direct.Parameters.Protocol.extract,
  `Direct.Parameters.prepare,
  `Direct.Parameters.bad_draws,
  `Direct.Count.good_probability,
  `Direct.Coding.inner_exists,
  `Direct.Coding.correctable_of_outer,
  `Direct.Coding.good_direction,
  `Direct.Coding.Grid.line_zero,
  `Direct.Scheme.block_links,
  `Direct.Scheme.decode,
  `Direct.Scheme.universe_size,
  `Direct.Scheme.test_iff,
  `Direct.Scheme.state_bound,
  `Direct.large_clock,
  `Direct.basis_clauses,
  `Direct.Pointer.exact_tree,
  `Direct.Pointer.oracle_extract,
  `Direct.Graphs.Events.finds_cover,
  `Direct.Graphs.Events.collisions,
  `Direct.Graphs.aggregate_error
]

private def profileTargets : List Name := [
  `Profile.Private.cubic,
  `Profile.Private.wire_count,
  `Profile.Private.invert,
  `Profile.Private.leaves,
  `Profile.Private.size,
  `Profile.Private.slots,
  `Profile.Private.fair,
  `Profile.payload,
  `Profile.lift_small,
  `Profile.lift_balanced,
  `Profile.slice_errors,
  `Profile.decode_size,
  `Profile.conditional_error,
  `Profile.mean_pass,
  `Profile.false_pass,
  `Profile.decode_two,
  `Profile.choose_two
]

/-- Walk transitive dependencies in the replayed kernel environment,
including declarations from external modules. Share the visited set
between all project roots, so each dependency is traversed only once. -/
private def auditAxioms (env : Environment) (items : Std.HashMap Name ConstantInfo) : IO Unit := do
  let roots := items.toList.map Prod.fst
  let (_, audit) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for name in audit.axioms do
    unless allowed.contains name do
      throw <| IO.userError s!"Unapproved transitive axiom {name}"
  IO.println s!"Transitive axioms of all safe project declarations: {audit.axioms}"

def main (args : List String) : IO Unit := do
  unless args = [] || args = ["direct"] || args = ["all"] do
    throw <| IO.userError "Expected no argument, direct, or all"
  let includeProfile := args == ["all"]
  let includeDirect := args == ["direct"] || includeProfile
  let expected := if includeDirect then targets ++ directTargets else targets
  let expected := if includeProfile then expected ++ profileTargets else expected
  initSearchPath (← findSysroot)
  let mut todo : List Name := if includeDirect then [`Barrier, `Direct] else [`Barrier]
  if includeProfile then todo := `Profile :: todo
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
      if (`Barrier).isPrefixOf i.module || (includeDirect && (`Direct).isPrefixOf i.module) ||
          (includeProfile && (`Profile).isPrefixOf i.module) then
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
  for name in expected do
    unless items.contains name && !base.contains name do
      throw <| IO.userError s!"Missing or previously imported target {name}"
  let fresh ← base.replay items
  auditAxioms fresh items
  for name in expected do
    let some (.thmInfo _) := fresh.find? name
      | throw <| IO.userError s!"Missing replayed theorem {name}"
    IO.println s!"Replayed {name}"
  IO.println s!"Replayed {items.size} safe declarations from {seen.length} project modules"
  IO.println s!"Excluded {skipped} unsafe or partial compiler declarations"
