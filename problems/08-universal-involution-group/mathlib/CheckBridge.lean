import Lean.Replay

/-!
Audit the optional theorem in mathlib notation. The project inputs must
already have passed the main proof check. Compare every shared declaration,
replay the additional library dependencies from an empty kernel environment
and check the bridge itself over the two verified inputs.
-/

open Lean
namespace CheckBridge

private def sameQuot : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

private def identical (x y : ConstantInfo) : Bool :=
  x.name == y.name && x.levelParams == y.levelParams && x.type.equal y.type &&
  match x,y with
  | .axiomInfo a, .axiomInfo b => a == b
  | .quotInfo a, .quotInfo b => sameQuot a.kind b.kind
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

def closure (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let allowed := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if selected.contains name then continue
    let some ci := env.toKernelEnv.find? name | throw <| IO.userError s!"Missing declaration {name}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {name}"
    selected := selected.insert name ci
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains name do
        throw <| IO.userError s!"Rejected axiom {name}"
      pure ()
    | .inductInfo i =>
      pending := i.all ++ i.ctors ++ pending
    | .ctorInfo i => pending := i.induct :: pending
    | _ => pure ()
    for n in ci.getUsedConstantsAsSet do
      if !selected.contains n then pending := n :: pending
  return selected


private def compare (actual : Environment) (n : Name) (c : ConstantInfo) : IO Unit := do
  let some out := actual.toKernelEnv.find? n | throw <| IO.userError s!"Missing copy {n}"
  unless identical out c do throw <| IO.userError s!"Different declaration {n}"


private def library (env : Environment) (constants : Std.HashMap Name ConstantInfo) : IO Unit := do
  -- The elaborator's asynchronous name index is scoped to one module.
  -- In Lean 4.19 two private declarations from different modules can have
  -- the same user-facing name. Rebuild that index between modules while
  -- keeping exactly the kernel environment already checked.
  let mut groups : Array (Std.HashMap Name ConstantInfo) :=
    Array.replicate env.header.moduleNames.size {}
  for (n, ci) in constants do
    let some idx := env.getModuleIdxFor? n
      | throw <| IO.userError s!"No defining module for {n}"
    groups := groups.modify idx.toNat fun g => g.insert n ci
  (← IO.getStdout).flush
  let mut checked ← mkEmptyEnvironment
  let mut total := 0
  for group in groups do
    if group.isEmpty then continue
    let block ← checked.replay group
    checked := Environment.ofKernelEnv block.toKernelEnv
    if total / 10000 != (total + group.size) / 10000 then
      IO.println s!"Checked {total + group.size} declarations"
      (← IO.getStdout).flush
    total := total + group.size
  if total != constants.size then
    throw <| IO.userError "Incomplete replay"

  for (n,c) in constants do compare checked n c

def run (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := names.map String.toName
  unless roots.length == 44 && roots.eraseDups.length == 44 do
    throw <| IO.userError "Expected the 44 project results"
  let project ← importModules #[{module := `Acceptance}] {}
  for n in roots do
    let some (.thmInfo _) := project.toKernelEnv.find? n
      | throw <| IO.userError s!"Missing project theorem {n}"
  let approved ← closure project roots
  let deps : Array Import := #[{module := `Mathlib.GroupTheory.Index},
    {module := `Mathlib.GroupTheory.OrderOfElement}]
  let lib ← importModules deps {}
  let joint ← importModules (#[{module := `Acceptance}] ++ deps) {}
  let full ← importModules #[{module := `MathlibCheck}] {}
  let name := `UniversalInvolutionGroup.MathlibCheck.answer
  let some (.thmInfo _) := full.toKernelEnv.find? name
    | throw <| IO.userError "Missing answer"
  let all ← closure full [name]
  let mut wanted := []
  let mut shared := 0
  let mut client : Std.HashMap Name ConstantInfo := {}
  for (n,c) in all do
    if lib.contains n then
      compare lib n c
      compare joint n c
      wanted := n :: wanted
    else if project.contains n then
      unless approved.contains n do
        throw <| IO.userError s!"Dependency outside the project audit {n}"
      compare project n c
      compare joint n c
      shared := shared + 1
    else
      let some idx := full.getModuleIdxFor? n
        | throw <| IO.userError s!"Unowned declaration {n}"
      if joint.contains n || full.header.moduleNames[idx.toNat]! != `MathlibCheck then
        throw <| IO.userError s!"Unexpected declaration {n}"
      client := client.insert n c
  let constants ← closure lib wanted
  unless 0 < constants.size && constants.size == wanted.length &&
      0 < shared && client.contains name &&
      all.size == constants.size + shared + client.size do
    throw <| IO.userError "Incomplete coverage"
  IO.println s!"Checked the names of {roots.length} project results."
  IO.println s!"Answer depends on {all.size} declarations including itself."
  IO.println s!"Library {constants.size}, project {shared}, bridge {client.size}."
  for (n,c) in all do
    if let .axiomInfo _ := c then IO.println s!"Accepted axiom {n}"
  (← IO.getStdout).flush
  let checked ← joint.replay client
  for (n,c) in all do compare checked n c
  let audited ← closure checked [name]
  unless audited.size == all.size do throw <| IO.userError "Changed dependency closure"
  IO.println "Replayed the bridge and compared the full closure."
  IO.println "Replaying the library dependencies from an empty environment."
  (← IO.getStdout).flush
  library lib constants
  IO.println s!"Verified {name} over the checked project results."

end CheckBridge

def main (names : List String) : IO Unit := CheckBridge.run names
