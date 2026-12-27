import Lean.Replay

/-!
Supplementary check for the 02 and 08 replays over the standard library.
Find the entire transitive closure of the named project theorems. Extract
exactly the part supplied by the initial environment, compare each entry
and replay that closed set in a new, empty kernel. This program does not
repeat the local reductions in the project checkers.
-/

open Lean
namespace LibraryReplay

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

def run (mode top : String) (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let baseImports : Array Import ← match mode with
    | "02" => pure #[{module := `Init}, {module := `Std}]
    | "08" => pure #[{module := `Std}]
    | _ => throw <| IO.userError "Expected 02 or 08"
  let env ← importModules baseImports {}
  let full ← importModules #[{module := top.toName}] {}
  let roots := names.map String.toName
  if roots.isEmpty || roots.eraseDups.length != roots.length then
    throw <| IO.userError "Empty or duplicate root list"
  for n in roots do
    if env.contains n then throw <| IO.userError s!"Standard root {n}"
    let some (.thmInfo _) := full.toKernelEnv.find? n | throw <| IO.userError s!"Expected theorem {n}"
  let all ← closure full roots
  let mut wanted := []
  for (n,c) in all do
    if env.contains n then
      compare env n c
      wanted := n :: wanted
    else if let .axiomInfo _ := c then
      throw <| IO.userError s!"Axiom outside standard library {n}"
  let constants ← closure env wanted
  unless 0 < constants.size && constants.size == wanted.length do
    throw <| IO.userError "Base dependencies are not closed"
  IO.println s!"{mode} {top}: {roots.length} theorems, {all.size} dependencies including roots"
  IO.println s!"Base declarations {constants.size}, outside the base {all.size - constants.size}"
  for (n,c) in constants do
    if let .axiomInfo _ := c then IO.println s!"Base axiom {n}"
  IO.println s!"Replaying {constants.size} declarations into an empty environment"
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
  for n in roots do IO.println s!"Standard dependency check passed for {n}"
  IO.println s!"Compared all {total} standard declarations after replay from an empty environment."

end LibraryReplay

def main (args : List String) : IO Unit := do
  let mode :: mod :: names := args | throw <| IO.userError "Usage 02|08 MODULE THEOREM ..."
  LibraryReplay.run mode mod names
