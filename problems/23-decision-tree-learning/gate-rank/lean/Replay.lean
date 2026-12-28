import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-!
Adapted from this project’s barrier/lean/Replay.lean.
Check the local declarations again with Lean 4.19's kernel. The only
modules imported into the base environment are the external dependencies.
Read the project files as data. Check the replayed environment for the
requested theorem names, rejecting missing modules and any new axiom in the safe fragment.
-/

open Lean

private def expected : List Name := [
  `CubeTree.Activation.transfer,
  `CubeTree.Activation.activated,
  `CubeTree.Activation.first,
  `CubeTree.Activation.work,
  `CubeTree.Activation.bill,
  `CubeTree.slack_inc,
  `CubeTree.slack_strict,
  `CubeTree.trail_bound,
  `CubeTree.below_budget,
  `CubeTree.room,
  `CubeTree.normal,
  `CubeTree.bill,
  `CubeTree.assembled,
  `CubeTree.tree_bound,
  `CubeTree.ordinary,
  `CubeTree.Bill.one_chain_step,
  `CubeTree.Bill.two_lists,
  `CubeTree.Bill.segment,
  `CubeTree.Bill.epochs,
  `CubeTree.Bill.bill,
  `CubeTree.BoardCuts.shared,
  `CubeTree.BoardCuts.remove,
  `CubeTree.BoardCuts.packing,
  `CubeTree.BoardCuts.few,
  `CubeTree.BoardCuts.indistinct,
  `CubeTree.BoardCuts.admissible,
  `CubeTree.Boundary.mem,
  `CubeTree.Boundary.grow,
  `CubeTree.Boundary.closed_union,
  `CubeTree.Boundary.border_size,
  `CubeTree.Boundary.submodular,
  `CubeTree.Boundary.dominate,
  `CubeTree.Boundary.extra,
  `CubeTree.Boundary.spent,
  `CubeTree.Survey.twice,
  `CubeTree.Survey.avoid,
  `CubeTree.Survey.pair_step,
  `CubeTree.Survey.cancellation,
  `CubeTree.Survey.read_cost,
  `CubeTree.Survey.last_probe,
  `CubeTree.Tree.ticket_lt,
  `CubeTree.Tree.insert_comp,
  `CubeTree.Tree.nested_core,
  `CubeTree.Tree.gap_step,
  `CubeTree.Tree.core_gap,
  `CubeTree.Tree.witnessed_cover,
  `CubeTree.Reserve.ordered_cost,
  `CubeTree.Reserve.flatten,
  `CubeTree.Reserve.recover,
  `CubeTree.Reserve.coarse_bill,
  `CubeTree.Sections.mix_diag,
  `CubeTree.Sections.outside_identity,
  `CubeTree.Sections.exchange,
  `CubeTree.Sections.single,
  `CubeTree.Sections.color,
  `CubeTree.Sections.outer_wins,
  `CubeTree.Tree.window,
  `CubeTree.Tree.paid,
  `CubeTree.Tree.projected,
  `CubeTree.Tree.price_project,
  `CubeTree.Tree.valve_fix,
  `CubeTree.Tree.merge,
  `CubeTree.Tree.valve_cost,
  `CubeTree.Committed.same_diag,
  `CubeTree.Committed.one_point,
  `CubeTree.Committed.ignored_if_changed,
  `CubeTree.Committed.active_equal,
  `CubeTree.Committed.add_pin,
  `CubeTree.Committed.forget,
  `CubeTree.Committed.retain_touched,
  `CubeTree.Committed.all_meet,
  `CubeTree.Cone.section_cost,
  `CubeTree.Cone.section_eval,
  `CubeTree.Cone.just_one,
  `CubeTree.Cone.together_child,
  `CubeTree.Cone.fix_prod,
  `CubeTree.Cone.product,
  `CubeTree.Sections.select_increasing,
  `CubeTree.Sections.select_block,
  `CubeTree.Sections.different,
  `CubeTree.Sections.inactive,
  `CubeTree.Sections.preserve,
  `CubeTree.Sections.backward,
  `CubeTree.Sections.refine_or_keep,
  `CubeTree.Deductions.double_count,
  `CubeTree.Deductions.hit_price,
  `CubeTree.Deductions.deduct,
  `CubeTree.Defer.continuation,
  `CubeTree.Defer.positive,
  `CubeTree.Defer.needed,
  `CubeTree.Defer.prefix_bound,
  `CubeTree.Defer.lower_corner,
  `CubeTree.Defer.upper_corner,
  `CubeTree.Defer.one_left,
  `CubeTree.Direction.both,
  `CubeTree.Direction.live,
  `CubeTree.Direction.minimum,
  `CubeTree.Direction.lower,
  `CubeTree.Direction.positive,
  `CubeTree.Direction.unit,
  `CubeTree.Direction.fix_le,
  `CubeTree.Direction.split,
  `CubeTree.Direction.budget,
  `CubeTree.Discount.predict,
  `CubeTree.Discount.plug_fee,
  `CubeTree.Discount.rank_truncated,
  `CubeTree.Discount.paid_tail,
  `CubeTree.Discount.omitted,
  `CubeTree.Discount.clean,
  `CubeTree.Discount.cap_twice,
  `CubeTree.Discount.reach,
  `CubeTree.Discount.guarantee,
  `CubeTree.DownCut.size,
  `CubeTree.DownCut.collect,
  `CubeTree.DownCut.growth,
  `CubeTree.DownCut.layer,
  `CubeTree.DownCut.cut,
  `CubeTree.Tree.all_zero,
  `CubeTree.Tree.join_sparse,
  `CubeTree.Tree.sparse_rank,
  `CubeTree.Tree.sparse_bound,
  `CubeTree.Tree.in_range,
  `CubeTree.Tree.same_leaf,
  `CubeTree.Tree.down,
  `CubeTree.Tree.injection,
  `CubeTree.Tree.count,
  `CubeTree.Faces.restriction,
  `CubeTree.Faces.anti,
  `CubeTree.Faces.single,
  `CubeTree.Faces.total,
  `CubeTree.Faces.cutoff,
  `CubeTree.Faces.width,
  `CubeTree.Forecast.step_le,
  `CubeTree.Forecast.canStop,
  `CubeTree.Forecast.pastPeak,
  `CubeTree.Forecast.peak,
  `CubeTree.Forecast.variance,
  `CubeTree.Forecast.horizon,
  `CubeTree.Reset.frontier_bound,
  `CubeTree.Reset.true_root,
  `CubeTree.Simulation.transfer,
  `CubeTree.Simulation.choose_monotone,
  `CubeTree.Grid.cross,
  `CubeTree.Grid.round_exits,
  `CubeTree.Grid.neighbors,
  `CubeTree.Grid.payer,
  `CubeTree.Grid.charge,
  `CubeTree.Grid.minimum,
  `CubeTree.dyadic,
  `CubeTree.accuracy,
  `CubeTree.learner,
  `CubeTree.Survey.cost_pos,
  `CubeTree.Survey.inside,
  `CubeTree.Survey.keep_weight,
  `CubeTree.Survey.finishes,
  `CubeTree.Hidden.pair,
  `CubeTree.Hidden.fresh_bit,
  `CubeTree.Hidden.advantage,
  `CubeTree.Hidden.cut,
  `CubeTree.Hits.simulation,
  `CubeTree.Hits.shrink,
  `CubeTree.Hits.reduce,
  `CubeTree.Hits.done,
  `CubeTree.Hits.target,
  `CubeTree.Hits.one_request,
  `CubeTree.Interleave.outside,
  `CubeTree.Interleave.change,
  `CubeTree.Interleave.pairBound,
  `CubeTree.Interleave.payout,
  `CubeTree.Interleave.product,
  `CubeTree.Iteration.factor_mono,
  `CubeTree.Iteration.stabilize_mono,
  `CubeTree.Iteration.thirteen,
  `CubeTree.Iteration.crossing,
  `CubeTree.Iteration.double,
  `CubeTree.Iteration.tail,
  `CubeTree.Tree.joint_decode,
  `CubeTree.Tree.joint_total,
  `CubeTree.Tree.joint_cutoff,
  `CubeTree.Tree.joint_width,
  `CubeTree.Tree.necessary_le,
  `CubeTree.Tree.necessary_achieved,
  `CubeTree.Tree.necessary_anti,
  `CubeTree.Tree.necessary_total,
  `CubeTree.LastRead.stable,
  `CubeTree.LastRead.last,
  `CubeTree.LastRead.conjunction,
  `CubeTree.Leader.private_hit,
  `CubeTree.Leader.minimal,
  `CubeTree.Tree.path_of_agreement,
  `CubeTree.Tree.zero_leaf,
  `CubeTree.Tree.mismatch_ok,
  `CubeTree.Tree.mismatch_bad,
  `CubeTree.Tree.query_success,
  `CubeTree.Tree.bounded,
  `CubeTree.Tree.exact_loop,
  `CubeTree.Tree.same_answers,
  `CubeTree.Tree.unchanged,
  `CubeTree.Tree.required,
  `CubeTree.Tree.signature,
  `CubeTree.Tree.merge_face,
  `CubeTree.Tree.inject_face,
  `CubeTree.Tree.apart,
  `CubeTree.Tree.excess,
  `CubeTree.Reset.edge_floor,
  `CubeTree.Reset.score_floor,
  `CubeTree.Reset.optimum,
  `CubeTree.Reset.comparison_gap,
  `CubeTree.Lookahead.quadratic,
  `CubeTree.Lookahead.quadraticConvex,
  `CubeTree.Lookahead.Experiment.gain,
  `CubeTree.Lookahead.Experiment.acrossLeaves,
  `CubeTree.Lookahead.Experiment.reserve,
  `CubeTree.Lookahead.weakTest,
  `CubeTree.Lookahead.frequency,
  `CubeTree.Lookahead.budget,
  `CubeTree.Lookahead.reroot,
  `CubeTree.Margin.alternate,
  `CubeTree.Margin.candidate,
  `CubeTree.Margin.overshoot,
  `CubeTree.Margin.abandon,
  `CubeTree.Margin.replay,
  `CubeTree.Margin.scale,
  `CubeTree.Margin.slot_price,
  `CubeTree.Moments.decompose,
  `CubeTree.Moments.dominates,
  `CubeTree.Moments.one_step,
  `CubeTree.Moments.adaptive,
  `CubeTree.Packing.heavy,
  `CubeTree.Packing.either,
  `CubeTree.Phases.two,
  `CubeTree.Phases.small,
  `CubeTree.Phases.spare,
  `CubeTree.Phases.single,
  `CubeTree.Phases.large,
  `CubeTree.Placement.placement,
  `CubeTree.Placement.catalogue,
  `CubeTree.BoardGate.increasing,
  `CubeTree.BoardGate.section_at,
  `CubeTree.BoardGate.unmatched,
  `CubeTree.BoardGate.activation,
  `CubeTree.BoardGate.all_high,
  `CubeTree.Powered.absorb,
  `CubeTree.Powered.spare,
  `CubeTree.Powered.large,
  `CubeTree.Powered.close,
  `CubeTree.Grid.compare,
  `CubeTree.Grid.lower,
  `CubeTree.Grid.upper,
  `CubeTree.Grid.logBound,
  `CubeTree.Grid.missing,
  `CubeTree.Race.combine,
  `CubeTree.Race.same,
  `CubeTree.Race.update_le,
  `CubeTree.Race.increase,
  `CubeTree.Race.affine,
  `CubeTree.Race.adaptive,
  `CubeTree.fork_bounds,
  `CubeTree.fork_mono,
  `CubeTree.fork_plus,
  `CubeTree.fork_limit,
  `CubeTree.pow_fork,
  `CubeTree.pow_drop,
  `CubeTree.Tree.size_rank,
  `CubeTree.Tree.cap_size,
  `CubeTree.Tree.agree_short,
  `CubeTree.Tree.plug_size,
  `CubeTree.Tree.plug_rank,
  `CubeTree.RankSearch.add_pin,
  `CubeTree.RankSearch.step_state,
  `CubeTree.RankSearch.increased,
  `CubeTree.RankSearch.selected,
  `CubeTree.RankSearch.missing,
  `CubeTree.RankSearch.fixed_child,
  `CubeTree.RankSearch.infeasible,
  `CubeTree.RankSearch.leaf_valid,
  `CubeTree.RankSearch.join,
  `CubeTree.RankSearch.sound,
  `CubeTree.RankSearch.search,
  `CubeTree.Ranked.inject_price,
  `CubeTree.Ranked.rank_bound,
  `CubeTree.Ranked.subset_cost,
  `CubeTree.Ranked.survives,
  `CubeTree.Ranked.safe_width,
  `CubeTree.Sections.inside_both,
  `CubeTree.Sections.closed,
  `CubeTree.Sections.reach_min,
  `CubeTree.Sections.sink,
  `CubeTree.Sections.shorter,
  `CubeTree.Sections.closure,
  `CubeTree.Reserve.pascal,
  `CubeTree.Reserve.monotone,
  `CubeTree.Reserve.combine,
  `CubeTree.Reserve.projection,
  `CubeTree.Reserve.joined,
  `CubeTree.Reserve.price,
  `CubeTree.Reserve.select,
  `CubeTree.Reserve.paid,
  `CubeTree.Reserve.path_budget,
  `CubeTree.Reset.triangle,
  `CubeTree.Reset.halves,
  `CubeTree.Reset.eval_forced,
  `CubeTree.Reset.pin_smaller,
  `CubeTree.Reset.ignored,
  `CubeTree.Reset.can_force,
  `CubeTree.Reset.still_ignored,
  `CubeTree.Reset.still_fresh,
  `CubeTree.Reset.unchanged_off,
  `CubeTree.Reset.split_loss,
  `CubeTree.Reset.realize,
  `CubeTree.Reset.symmetric,
  `CubeTree.Reset.dist_self,
  `CubeTree.Reset.charge_bound,
  `CubeTree.Reset.comparator,
  `CubeTree.Selector.missed,
  `CubeTree.Selector.large_fibers,
  `CubeTree.Port.enlarge,
  `CubeTree.Port.at_end,
  `CubeTree.Port.descend,
  `CubeTree.Port.simulate,
  `CubeTree.Port.down,
  `CubeTree.Port.ordered,
  `CubeTree.Port.fixed_label,
  `CubeTree.Port.one_name,
  `CubeTree.Port.refine_one,
  `CubeTree.Port.refine_both,
  `CubeTree.Port.continuations,
  `CubeTree.Port.attach_leaves,
  `CubeTree.Port.attach_eval,
  `CubeTree.Port.allow,
  `CubeTree.Port.silent,
  `CubeTree.Port.constant_exit,
  `CubeTree.Port.divide,
  `CubeTree.Port.exit_count,
  `CubeTree.Port.traverse,
  `CubeTree.Port.final_stage,
  `CubeTree.Port.two_trees,
  `CubeTree.Port.ordered_tree,
  `CubeTree.Serial.product,
  `CubeTree.Serial.right_counts,
  `CubeTree.Serial.right_eval,
  `CubeTree.Serial.correct,
  `CubeTree.Serial.zeros,
  `CubeTree.Serial.ones,
  `CubeTree.Serial.charge,
  `CubeTree.Serial.optimal,
  `CubeTree.Shadow.absent,
  `CubeTree.Shadow.split_disjoint,
  `CubeTree.Shadow.split_injective,
  `CubeTree.Shadow.recover_slices,
  `CubeTree.Shadow.slice_size,
  `CubeTree.Shadow.drop_both,
  `CubeTree.Shadow.split_sum,
  `CubeTree.Shadow.split_top,
  `CubeTree.Shadow.left_sub,
  `CubeTree.Shadow.right_sub,
  `CubeTree.Shadow.extend_detects,
  `CubeTree.Shadow.extend_basis,
  `CubeTree.Shadow.basis,
  `CubeTree.Shadow.witness,
  `CubeTree.Shadow.sparsity,
  `CubeTree.Shadow.at_complement,
  `CubeTree.Shadow.two_orientations,
  `CubeTree.Slot.insert_bound,
  `CubeTree.Slot.path,
  `CubeTree.Slot.shortlist,
  `CubeTree.Slot.mentioned,
  `CubeTree.Tree.upward,
  `CubeTree.Tree.Below.trans,
  `CubeTree.Tree.drop_le,
  `CubeTree.Tree.below_drop,
  `CubeTree.Tree.drop_mono,
  `CubeTree.Tree.scan,
  `CubeTree.Tree.extremes_iff,
  `CubeTree.Tree.counterexample,
  `CubeTree.Product.self_narrow,
  `CubeTree.Product.narrow_safe,
  `CubeTree.Product.narrow_compat,
  `CubeTree.Product.narrow_reads,
  `CubeTree.Product.pull,
  `CubeTree.Product.promote,
  `CubeTree.Product.request,
  `CubeTree.Product.split_const,
  `CubeTree.Product.simulate,
  `CubeTree.Product.composition,
  `CubeTree.Six.sound,
  `CubeTree.Six.meet_join,
  `CubeTree.Six.verified,
  `CubeTree.Six.five,
  `CubeTree.Six.faces,
  `CubeTree.Six.support,
  `CubeTree.Slot.optimal,
  `CubeTree.Slot.lower,
  `CubeTree.Slot.restrict,
  `CubeTree.Slot.join,
  `CubeTree.Slot.forced,
  `CubeTree.Slot.attain,
  `CubeTree.Slot.choose_side,
  `CubeTree.Slot.terminal,
  `CubeTree.Slot.live_raw,
  `CubeTree.Slot.step_raw,
  `CubeTree.Slot.keep,
  `CubeTree.Slot.scale_le,
  `CubeTree.Slot.scale_cut,
  `CubeTree.Slot.scale_here,
  `CubeTree.Slot.scale_pos,
  `CubeTree.Slot.save,
  `CubeTree.Slot.no_query,
  `CubeTree.Slot.paid_query,
  `CubeTree.Slot.bound_larger,
  `CubeTree.Slot.simulate,
  `CubeTree.Slot.separator,
  `CubeTree.Survey.closed,
  `CubeTree.Survey.insensitive,
  `CubeTree.Survey.only_word,
  `CubeTree.Survey.test,
  `CubeTree.Survey.both,
  `CubeTree.Survey.either,
  `CubeTree.Swaps.locate,
  `CubeTree.Swaps.genuine,
  `CubeTree.Swaps.mark,
  `CubeTree.Swaps.bound,
  `CubeTree.Telescope.Plan.stopped,
  `CubeTree.Telescope.Plan.count,
  `CubeTree.Telescope.update,
  `CubeTree.Telescope.transfer,
  `CubeTree.Telescope.mass,
  `CubeTree.Ten.rising,
  `CubeTree.Ten.increasing,
  `CubeTree.Ten.paired,
  `CubeTree.Ten.data,
  `CubeTree.Ten.control,
  `CubeTree.Ten.balanced,
  `CubeTree.Ten.spectrum,
  `CubeTree.RankSearch.terminal,
  `CubeTree.Thinning.capture,
  `CubeTree.Thinning.length,
  `CubeTree.Thinning.crossing,
  `CubeTree.Thinning.late,
  `CubeTree.Thinning.paid,
  `CubeTree.Traffic.recover,
  `CubeTree.Traffic.volume,
  `CubeTree.Traffic.total_work,
  `CubeTree.Tree.flip_long,
  `CubeTree.Tree.recurrence,
  `CubeTree.Tree.volume,
  `CubeTree.Tree.compile,
  `CubeTree.Tree.exact_of_extreme,
  `CubeTree.Tree.verified,
  `CubeTree.Tree.failed,
  `CubeTree.Tree.progress,
  `CubeTree.Tree.eval_pin,
  `CubeTree.Tree.weight_pin,
  `CubeTree.Tree.eval_prune,
  `CubeTree.Tree.weight_prune,
  `CubeTree.Product.hard_live,
  `CubeTree.Product.live_hard,
  `CubeTree.Product.loss,
  `CubeTree.WitnessPlay.new_bit,
  `CubeTree.WitnessPlay.progress,
  `CubeTree.WitnessPlay.projection,
  `CubeTree.WitnessPlay.discoveries]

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

/-- A private helper in each of two files may have the same display name.
Lean 4.19's asynchronous index requires such names to be unique within
one module. Carry the checked kernel environment across actual module
boundaries, rebuilding only the elaborator wrapper. Use kernel lookups for declarations already
replayed because the wrapper holds no previous async tasks. No project module
is imported, no declarations are renamed or skipped. -/
private structure UnitData where
  name : Name
  before : List Name
  entries : Std.HashMap Name ConstantInfo

private def replayUnits (base : Environment) (work : List UnitData)
    (items : Std.HashMap Name ConstantInfo) : IO Environment := do
  let mut env := base
  let mut left := work
  let mut done : NameSet := {}
  let mut total := 0
  while !left.isEmpty do
    let mut future : List UnitData := []
    for part in left do
      if part.before.all fun n => done.contains n then
        for (name, _) in part.entries.toList do
          if (env.toKernelEnv.find? name).isSome then
            throw <| IO.userError s!"Already present before replay {name}"
        let checked ← env.replay part.entries
        env := Environment.ofKernelEnv checked.toKernelEnv
        done := done.insert part.name
        total := total + part.entries.size
      else
        future := part :: future
    unless future.length < left.length do
      throw <| IO.userError "Project imports did not admit a replay order"
    left := future.reverse
  unless total == items.size do
    throw <| IO.userError s!"Replayed {total} of {items.size} safe declarations"
  for (name, _) in items.toList do
    unless (env.toKernelEnv.find? name).isSome do
      throw <| IO.userError s!"Missing safe declaration after replay {name}"
  return env

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo : List Name := [`Monotone]
  let mut seen : List Name := []
  let mut deps : Array Import := #[]
  let mut items : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut work : List UnitData := []
  while !todo.isEmpty do
    let mod := todo.head!
    todo := todo.tail!
    if seen.contains mod then continue
    seen := mod :: seen
    let (data, _) ← readModuleData (← findOLean mod)
    let mut before := []
    let mut unit : Std.HashMap Name ConstantInfo := {}
    for i in data.imports do
      if (`Monotone).isPrefixOf i.module then
        before := i.module :: before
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
        unit := unit.insert ci.name ci
    work := ⟨mod,before,unit⟩ :: work
  let base ← importModules deps {} (trustLevel := 0)
  for mod in seen do
    if (base.getModuleIdx? mod).isSome then
      throw <| IO.userError s!"Already imported {mod}"
  for name in expected do
    unless items.contains name && !(base.toKernelEnv.find? name).isSome do
      throw <| IO.userError s!"Missing or previously imported target {name}"
  let fresh ← replayUnits base work items
  auditAxioms fresh items
  for name in expected do
    let some (.thmInfo _) := fresh.toKernelEnv.find? name
      | throw <| IO.userError s!"Missing replayed theorem {name}"
    IO.println s!"Replayed {name}"
  IO.println s!"Replayed {items.size} safe declarations from {seen.length} project modules"
  IO.println s!"Excluded {skipped} unsafe or partial compiler declarations"
