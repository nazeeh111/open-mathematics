import Lean.Replay
import Lean.Util.CollectAxioms

/-! Recheck the cost certificate and the original probability model.
    Import Mathlib normally. Read project objects as data and replay
    their mathematical declarations, one module at a time. -/
open Lean

namespace ComparisonReplay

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
    unless nm.startsWith "Prophet58." || nm.startsWith "Comparison." ||
        nm.startsWith "Lag." || nm.startsWith "ClockSixtyFive" || ["Point", "First", "Check", "Examples", "Starter",
          "Middle", "Window", "Cruise", "ChannelFive", "LongFive", "Narrow",
          "Pass18From5", "Pass18From10", "Pass18From21", "Pass18From44", "Pass18From101",
          "Row18", "Region", "VerifiedScope"].contains nm do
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
  let some target := items.back? | failCheck "no project modules"
  let expect := match target.name.toString with
    | "ClockSixtyFiveScope" => ["Row18","Region","ClockSixtyFiveComparison",
        "Comparison.Earlier","Comparison.Assemble","Comparison.FastParcel","Comparison.Settlement"]
    | "ClockSixtyFiveComparison" => ["Comparison.Earlier","ClockSixtyFiveProfiles",
        "ClockSixtyFiveStart","ClockSixtyFiveBand00","ClockSixtyFiveQuick25",
        "Comparison.Assemble","Comparison.FastParcel","Comparison.Settlement"]
    | "First" => ["Point","Comparison.Evidence"]
    | "Check" => ["Prophet58.ReachComplete"]
    | "Comparison.EncounterMin" => ["Comparison.Encounter","Comparison.EncounterGoal",
        "Comparison.EncounterBirth"]
    | "Comparison.ShorterBudget" => ["Comparison.FromClock","Comparison.Rising"]
    | "Comparison.RaceSupport" => ["Comparison.ContactOrder","Comparison.OrderedPolicy",
        "Comparison.RaceMeeting","Comparison.RaceCredit","Comparison.RaceLine",
        "Comparison.RaceTime","Comparison.RaceBound","Comparison.OneSide"]
    | "Comparison.Earlier" => ["Comparison.Borrow","Comparison.BorrowRange",
        "Comparison.CapacityModel","Comparison.ShorterBudget","Comparison.ClockTest"]
    | "Comparison.ClockTest" => ["Comparison.Settlement","Comparison.Redeem",
        "Comparison.EndValues","Comparison.FastParcel","Comparison.Assemble",
        "Comparison.FirstFrame","Comparison.OpenBound","Comparison.CapacityModel",
        "Comparison.Credit","Comparison.CapacityRange"]
    | "Comparison.Settlement" => ["Comparison.FromClock","Comparison.NoSlack",
        "Comparison.Ticket","Comparison.Stripe","Comparison.StationPath","Comparison.LawClock"]
    | "Comparison.FromClock" => ["Comparison.HalfTime","Comparison.LateStart",
        "Comparison.Rising","Comparison.GeometricTime","Comparison.Evidence","Comparison.OneSide"]
    | "VerifiedScope" => ["First","ChannelFive","Narrow","LongFive",
        "Row18","Region","Comparison.EncounterMin","Comparison.CornerBook","Lag.Original",
        "Comparison.PriceLevels","Comparison.Timeline"]
    | _ => []
  unless !expect.isEmpty && expect.all (fun x => seen.contains x.toName) &&
      seen.contains "Prophet58.Seed".toName && external.toList.length > 0 do
    failCheck "incomplete endpoint closure"
  return external.toList.toArray.map fun n => { module := n }

def requireTheorems (name : Name) : List String :=
  match name.toString with
  | "ClockSixtyFiveScope" => ["in_window","size","comparison","weak_problem","strict_problem",
      "outside_seeds"].map ("Prophet58.Support.ClockScope." ++ ·)
  | "ClockSixtyFiveComparison" => ["checked","all_later","stronger","earlier"].map
      ("Prophet58.Encounter.Wait.Integer.ClockSixtyFive." ++ ·)
  | "ClockSixtyFiveStart" => ["Prophet58.Encounter.Wait.Integer.ClockSixtyFive.initial_ok"]
  | "Prophet58.MomentComplete" => ["Prophet58.Moment.verified_bound",
      "Prophet58.IID.moment_loss","Prophet58.IID.moment_seeded"]
  | "Check" => ["direct_outer","direct_outer_private","direct_two_scaled"].map
      ("Prophet58.IID." ++ ·)
  | "Prophet58.ReachComplete" => ["Prophet58.IID.outer_gap","Prophet58.IID.outer_seeded"]
  | "VerifiedScope" => ["Prophet58.Support.uncovered","Prophet58.Support.outside"]
  | "Row18" => ["weak_problem","strict_problem","eighteen","outside_seeds"].map
      ("Prophet58.Support.Region." ++ ·)
  | "Region" => ["Prophet58.Support.Region.size"]
  | "Comparison.CornerBook" => ["Prophet58.Support.Receipt.gap"]
  | "Comparison.Quantiles" => ["Prophet58.Share.corner"]
  | "Comparison.Ratio" => ["Prophet58.Support.many"]
  | "Narrow" => ["weak_problem","strict_problem","size","outside_seeds"].map
      ("Prophet58.Support.Reduction." ++ ·)
  | "LongFive" => ["Prophet58.Support.LongFive.private_shorter"]
  | "ChannelFive" => ["Prophet58.Support.Cruise.strongInterval"]
  | "Comparison.ShorterBudget" => ["Prophet58.Encounter.Rising.trim","Prophet58.Encounter.Rising.short_gap"]
  | "Comparison.Diagonal" => ["Prophet58.Threshold.Maximizer.diagonal"]
  | "Comparison.ContactOrder" => ["Prophet58.Threshold.Matched.monotone"]
  | "Comparison.OrderedPolicy" => ["Prophet58.Race.choose_plan"]
  | "Comparison.Race" => ["Prophet58.Race.ordered","Prophet58.Race.Plan.branches"]
  | "Comparison.RaceSum" => ["Prophet58.Race.Plan.reward","Prophet58.Race.reversed"]
  | "Comparison.RaceCredit" => ["Prophet58.Race.Plan.column","Prophet58.Race.Plan.row","Prophet58.Race.Plan.total"]
  | "Comparison.RaceMeeting" => ["Prophet58.Race.Covers.settle"]
  | "Comparison.RaceBound" => ["Prophet58.Race.Test.gap","Prophet58.Race.Test.bound"]
  | "Comparison.RaceLine" => ["Prophet58.Race.linear_iff"]
  | "Comparison.RaceTime" => ["Prophet58.Race.Piece.suffices","Prophet58.Race.Holds.join","Prophet58.Race.Holds.finish"]
  | "Comparison.RaceSupport" => ["Prophet58.Race.guard","Prophet58.Race.from_rays"]
  | "Comparison.Borrow" => ["Prophet58.Encounter.Wait.Line.short_comparison","Prophet58.Capacity.short_price"]
  | "Comparison.BorrowRange" => ["Prophet58.Capacity.Span.shortened","Prophet58.Capacity.Table.reuse"]
  | "Comparison.Earlier" => ["Prophet58.Capacity.Credit.rent","Prophet58.Capacity.Credit.earlier_test"]
  | "Comparison.Copositive" => ["Prophet58.Encounter.Wait.Square.exact"]
  | "Comparison.CompleteCell" => ["Prophet58.Encounter.Wait.Integer.exact_test"]
  | "Comparison.Drift" => ["Prophet58.Encounter.Wait.Integer.left_covers","Prophet58.Encounter.Wait.Integer.right_covers"]
  | "Comparison.FastLine" => ["Prophet58.Encounter.Wait.Integer.scan.correct"]
  | "Comparison.FastParcel" => ["Prophet58.Encounter.Wait.Integer.fastParcel.correct"]
  | "Comparison.Assemble" => ["Prophet58.Encounter.Wait.Integer.assemble","Prophet58.Encounter.Wait.Integer.Account.quantitative"]
  | "Comparison.FirstFrame" => ["Prophet58.Encounter.Wait.cover.with_front"]
  | "Comparison.EarlyFrame" => ["Prophet58.Encounter.Wait.Opening.available"]
  | "Comparison.MovingScale" => ["Prophet58.Encounter.Wait.Contact.extend_scale","Prophet58.Encounter.Wait.scale_size"]
  | "Comparison.OpenBound" => ["Prophet58.Encounter.Wait.Opening.weak","Prophet58.Encounter.Wait.Opening.original"]
  | "Comparison.Reprice" => ["Prophet58.Encounter.Wait.Integer.change_reference"]
  | "Comparison.CapacityChord" => ["Prophet58.Capacity.capacity_bound","Prophet58.Capacity.concave_loss"]
  | "Comparison.CapacityPrice" => ["Prophet58.Capacity.unit_chord","Prophet58.Capacity.price_identity"]
  | "Comparison.CapacityRange" => ["Prophet58.Capacity.Span.interpolate","Prophet58.Capacity.Span.later"]
  | "Comparison.CapacityTransfer" => ["Prophet58.Capacity.Table.gap","Prophet58.Capacity.Table.strict"]
  | "Comparison.EndValues" => ["Prophet58.Capacity.ends"]
  | "Comparison.Redeem" => ["Prophet58.Capacity.refunded","Prophet58.Capacity.Span.use_credit"]
  | "Comparison.CapacityModel" => ["Prophet58.Capacity.Table.model","Prophet58.Capacity.Table.ordinary"]
  | "Comparison.Credit" => ["tail_ok","near_paid","far_paid","quantitative"].map ("Prophet58.Capacity.Credit." ++ ·)
  | "Comparison.ClockTest" => ["wide","range_test","stronger_test"].map ("Prophet58.Capacity.Credit." ++ ·)
  | "Comparison.NoSlack" => ["Prophet58.Encounter.Wait.reachable.weak"]
  | "Comparison.Triangle" => ["Prophet58.Encounter.Wait.Square.nonneg"]
  | "Comparison.CrossSection" => ["Prophet58.Encounter.Wait.Cross.sound","Prophet58.Encounter.Wait.Station.of_both"]
  | "Comparison.Unbounded" => ["Prophet58.Encounter.Wait.Station.all"]
  | "Comparison.RootGuard" => ["Prophet58.Encounter.Wait.root_guard"]
  | "Comparison.RootArithmetic" => ["Prophet58.Encounter.Wait.Integer.price_sound","Prophet58.Encounter.Wait.Integer.guard_sound"]
  | "Comparison.Integral" => ["Prophet58.Encounter.Wait.Integer.scaled"]
  | "Comparison.Denominators" => ["Prophet58.Encounter.Wait.Integer.Block.bound"]
  | "Comparison.Ticket" => ["Prophet58.Encounter.Wait.Integer.Ticket.cross"]
  | "Comparison.Chain" => ["Prophet58.Encounter.Wait.Integer.chain.image","Prophet58.Encounter.Wait.Integer.Image.rep"]
  | "Comparison.Stripe" => ["Prophet58.Encounter.Wait.Integer.check_parent"]
  | "Comparison.SecantWall" => ["Prophet58.Encounter.Wait.Integer.walls"]
  | "Comparison.Parcel" => ["Prophet58.Encounter.Wait.Integer.Parcel.frame"]
  | "Comparison.StationPath" => ["Prophet58.Encounter.Wait.Integer.walk_sound"]
  | "Comparison.LawClock" => ["Prophet58.Encounter.Wait.Integer.weak","Prophet58.Encounter.Wait.Integer.original"]
  | "Comparison.Settlement" => ["Prophet58.Encounter.Wait.Integer.Account.strict","Prophet58.Encounter.Wait.Integer.Account.gap"]
  | "Comparison.Lift" => ["Prophet58.Encounter.Rising.move"]
  | "Comparison.Rising" => ["Prophet58.Encounter.Rising.comparison"]
  | "Comparison.GeometricTime" => ["Prophet58.Encounter.Wait.Clock.advance","Prophet58.Encounter.Wait.Clock.time"]
  | "Comparison.FlowTime" => ["Prophet58.Encounter.Wait.Plan.comparison"]
  | "Comparison.LateStart" => ["Prophet58.Encounter.Wait.Start.comparison"]
  | "Comparison.OneSide" => ["Prophet58.Encounter.Wait.Contact.requirement"]
  | "Comparison.Frame" => ["Prophet58.Encounter.Wait.Frame.from_price","Prophet58.Encounter.Wait.Frame.stop"]
  | "Comparison.Traverse" => ["Prophet58.Encounter.Wait.cover.comparison"]
  | "Comparison.HalfTime" => ["Prophet58.Encounter.Wait.Arc.pass"]
  | "Comparison.FromClock" => ["Prophet58.Encounter.Wait.Line.original"]
  | "Comparison.Timeline" => ["Prophet58.Encounter.Timeline.cover"]
  | "Comparison.AllLater" => ["Prophet58.Encounter.Bill.unbounded"]
  | "Comparison.JointBill" => ["Prophet58.Encounter.rectangle","Prophet58.Encounter.Coverage.comparison"]
  | "Comparison.Slope" => ["Prophet58.Encounter.required","Prophet58.Encounter.majorant"]
  | "Comparison.Increment" => ["Prophet58.Encounter.Barrier.transfer"]
  | "Comparison.PriceLevels" => ["Prophet58.Encounter.compact","Prophet58.Encounter.curved"]
  | "Comparison.EncounterMin" => ["Prophet58.Encounter.adapt","Prophet58.Encounter.affordable"]
  | "Comparison.Encounter" => ["Prophet58.Encounter.comparison"]
  | "Comparison.EncounterGoal" => ["Prophet58.Encounter.weak","Prophet58.Encounter.strict"]
  | "First" => ["first","first_seeded","shorter"].map ("Prophet58.Support.Trial." ++ ·)
  | "Point" => ["Prophet58.Support.Trial.paid"]
  | "Comparison.Quote" => ["Prophet58.Support.Quote.paid"]
  | "Comparison.Matrix" => ["Prophet58.Support.Batch.sound"]
  | "Prophet58.MomentData" => ["Prophet58.Moment.Jet.checked"]
  | "Prophet58.Seed" => ["Prophet58.IID.seeded_original"]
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
    if ci.name.getRoot == "ComparisonReplay".toName then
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
    let tmp := Name.num "ComparisonReplay.duplicate".toName repeated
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
    if ["Prophet58", "Comparison", "Lag"].contains name.getRoot.toString ||
        items.any (fun item => item.name == name) then
      failCheck s!"project module in trusted imports {name}"
  let base ← finalizeImport s imports {} 0 false false
  progress s!"Trusted external modules {s.moduleNames.size}"
  let mut state : Run := { env := base }
  let mut i := 0
  for item in items do
    state ← checkOne state item
    i := i + 1
    if i % 20 == 0 || item.name.toString.startsWith "Prophet58.BandData" ||
        item.name.toString.startsWith "Prophet58.MomentData" ||
        item.name.toString.startsWith "ClockSixtyFive" ||
        !(requireTheorems item.name).isEmpty then
      progress s!"Checked {i}/{items.size} through {item.name}"
    for n in requireTheorems item.name do
      progress s!"Accepted {n}"
  let count := items.foldl (fun n item => n + (requireTheorems item.name).length) 0
  unless state.endpoints == count && count ≥ 6 && state.freshCount > 0 do
    failCheck "missing conclusions"
  progress s!"Checked {state.freshCount} distinct declarations and {state.repeated} additional proofs"
  progress s!"Skipped {state.skipped} unsafe or partial implementation entries"
  progress s!"Of these, {state.unsafeAxioms} were marked as unsafe axioms"
  for n in state.traceState.visited do
    if n.getRoot != "ComparisonReplay".toName then
      let some c := state.env.toKernelEnv.find? n | failCheck s!"unresolved dependency {n}"
      if c.isUnsafe || c.isPartial then failCheck s!"nonlogical dependency {n}"
  progress s!"Axioms {state.traceState.axioms}"
  progress "Cost and model kernel replay passed"

end ComparisonReplay

open ComparisonReplay

def main (args : List String) : IO Unit := do
  let [mode, path] := args | failCheck "use inventory or replay with a module manifest"
  let lines ← IO.FS.lines path
  let items ← lines.mapM parse
  let imports ← plan items
  match mode with
  | "inventory" =>
    let mut found := 0
    for item in items do
      let data ← projectFile item
      for name in requireTheorems item.name do
        unless data.constants.any (fun c => c.name == name.toName && c.isTheorem) do
          failCheck s!"theorem missing in {item.name}: {name}"
        found := found + 1
    progress s!"Verified direct imports and owners of {found} named theorems"
  | "replay" => check items imports
  | _ => failCheck "unknown mode"
