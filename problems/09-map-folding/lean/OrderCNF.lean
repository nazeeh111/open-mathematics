import MapFolding
import Std.Sat.CNF.Dimacs
import Std.Sat.CNF.Relabel
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-!
Generate a CNF from the same crease directions and pages as `MapFolding.ValidStack`.
One variable represents each comparison in canonical cell order. The clauses forbid
reflexive comparisons, directed triangles, reversed creases, and same-page
alternation. The proof extends any valid stack to a satisfying valuation.

With `MapFolding.olean` on `LEAN_PATH`, run
`lean --run lean/OrderCNF.lean WIDTH BITS` to emit DIMACS.
Pass an additional positional LRAT path to check it against the generated formula.
-/

namespace MapFolding.OrderCNF

open Std.Sat
open Std.Tactic.BVDecide

private def cells (n : Nat) : List (Cell n) :=
  (List.finRange 3).flatMap fun row => (List.finRange n).map fun col => (row, col)

private def index (a : Cell n) : Nat := 3 * a.2.val + a.1.val

private theorem index_lt (a : Cell n) : index a < 3 * n := by
  have := a.1.isLt
  have := a.2.isLt
  unfold index
  omega

private theorem index_inj {a b : Cell n} (h : index a = index b) : a = b := by
  have aBound := a.1.isLt
  have bBound := b.1.isLt
  unfold index at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def number (ab : Cell n × Cell n) : Nat :=
  (3 * n) * index ab.1 + index ab.2

private theorem number_inj {a b : Cell n × Cell n} (h : number a = number b) : a = b := by
  have p : 0 < 3 * n := Nat.zero_lt_of_lt (index_lt a.1)
  have hr := congrArg (· % (3 * n)) h
  have hl := congrArg (· / (3 * n)) h
  simp only [number, Nat.mul_add_mod, Nat.mod_eq_of_lt (index_lt _)] at hr
  simp only [number, Nat.mul_add_div p, Nat.div_eq_of_lt (index_lt _), Nat.add_zero] at hl
  exact Prod.ext (index_inj hl) (index_inj hr)

private def literal (a b : Cell n) (positive : Bool) : Literal (Cell n × Cell n) :=
  if index a ≤ index b then ((a, b), positive) else ((b, a), !positive)

private def triangle (a b c : Cell n) : CNF (Cell n × Cell n) :=
  if index a < index b ∧ index b < index c then
    [[literal a b false, literal b c false, literal c a false],
     [literal a c false, literal c b false, literal b a false]]
  else []

private def crossing (e f : Crease n) : CNF (Cell n × Cell n) :=
  if e.side = f.side then
    [[literal e.lower f.lower false, literal f.lower e.upper false, literal e.upper f.upper false]]
  else []

private def relational (mv : Assignment n) : CNF (Cell n × Cell n) :=
  let fs := (segments n).map mv.segment
  (cells n).map (fun a => [literal a a false]) ++
  ((cells n).flatMap fun a => (cells n).flatMap fun b => (cells n).flatMap (triangle a b)) ++
  fs.map (fun e => [literal e.lower e.upper true]) ++
  (fs.flatMap fun e => fs.flatMap (crossing e))

/-- DIMACS variable indices are zero-based until serialized by `CNF.dimacs`. -/
def generate (mv : Assignment n) : CNF Nat := (relational mv).relabel number

private theorem literal_read {mv : Assignment n} {below : Cell n → Cell n → Prop}
    [DecidableRel below] (valid : ValidStack mv below) (a b : Cell n) (p : Bool) :
    (decide (below (literal a b p).1.1 (literal a b p).1.2) == (literal a b p).2) =
      (decide (below a b) == p) := by
  unfold literal
  split
  · rfl
  · rename_i h
    have ne : a ≠ b := by intro q; subst b; exact h (Nat.le_refl _)
    have oppose : below b a ↔ ¬ below a b := by
      constructor
      · intro ba ab
        exact valid.1 a (valid.2.1 ab ba)
      · intro na
        exact (valid.2.2.1 a b ne).resolve_left na
    cases p <;> by_cases ab : below a b <;> simp [oppose, ab]

private theorem relational_sat {mv : Assignment n} {below : Cell n → Cell n → Prop}
    [DecidableRel below] (valid : ValidStack mv below) :
    (relational mv).Sat (fun ab => decide (below ab.1 ab.2)) := by
  simp only [CNF.sat_def, relational, CNF.eval_append, Bool.and_eq_true]
  simp only [CNF.eval, List.all_eq_true, List.mem_map, List.mem_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    simp [CNF.Clause.eval, literal_read valid, valid.1]
  · rintro d ⟨a, _, b, _, c, _, hd⟩
    unfold triangle at hd
    split at hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          literal_read valid, beq_iff_eq, Bool.or_eq_true,
          decide_eq_false_iff_not]
        by_cases ab : below a b
        · by_cases bc : below b c
          · exact Or.inr (Or.inr (fun ca => valid.1 a (valid.2.1 (valid.2.1 ab bc) ca)))
          · exact Or.inr (Or.inl bc)
        · exact Or.inl ab
      · simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          literal_read valid, beq_iff_eq, Bool.or_eq_true,
          decide_eq_false_iff_not]
        by_cases ac : below a c
        · by_cases cb : below c b
          · exact Or.inr (Or.inr (fun ba => valid.1 a (valid.2.1 (valid.2.1 ac cb) ba)))
          · exact Or.inr (Or.inl cb)
        · exact Or.inl ac
    · simp at hd
  · rintro _ ⟨e, ⟨s, _, rfl⟩, rfl⟩
    simp [CNF.Clause.eval, literal_read valid, valid.2.2.2.1 s]
  · rintro d ⟨e, ⟨s, _, rfl⟩, f, ⟨t, _, rfl⟩, hd⟩
    unfold crossing at hd
    split at hd
    · rename_i hs
      simp only [List.mem_singleton] at hd
      subst d
      simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        literal_read valid, beq_iff_eq, Bool.or_eq_true,
        decide_eq_false_iff_not]
      by_cases ab : below (mv.segment s).lower (mv.segment t).lower
      · by_cases bc : below (mv.segment t).lower (mv.segment s).upper
        · exact Or.inr (Or.inr (fun cd => valid.2.2.2.2 s t hs (Or.inl ⟨ab, bc, cd⟩)))
        · exact Or.inr (Or.inl bc)
      · exact Or.inl ab
    · simp at hd

/-- An UNSAT result for this input's own formula rules out a valid stack. -/
theorem unsat_no_valid_stack (mv : Assignment n) (h : (generate mv).Unsat) :
    ¬ ∃ below, ValidStack mv below := by
  rintro ⟨below, valid⟩
  classical
  have unsat := (CNF.unsat_relabel_iff (fun {_ _} _ _ eq => number_inj eq)).1 h
  exact Bool.noConfusion ((relational_sat valid).symm.trans (unsat _))

/-- Recipes select small subformulas without constructing or scanning the full CNF. -/
inductive ClauseRecipe (n : Nat) where
  | diagonal (a : Cell n)
  | cycle (a b c : Cell n) (second : Bool)
  | direction (e : Segment n)
  | noCross (e f : Segment n)

private def selectedClause (mv : Assignment n) : ClauseRecipe n → CNF (Cell n × Cell n)
  | .diagonal a => [[literal a a false]]
  | .cycle a b c second => ((triangle a b c)[second.toNat]?).toList
  | .direction e => [[literal (mv.segment e).lower (mv.segment e).upper true]]
  | .noCross e f => crossing (mv.segment e) (mv.segment f)

def generateSelected (mv : Assignment n) (recipes : List (ClauseRecipe n)) : CNF Nat :=
  CNF.relabel number (recipes.flatMap (selectedClause mv))

private theorem mem_cell (a : Cell n) : a ∈ cells n := by
  rcases a with ⟨r, c⟩
  simp only [cells, List.mem_flatMap, List.mem_map]
  exact ⟨r, List.mem_ofFn.mpr ⟨r, rfl⟩, c, List.mem_ofFn.mpr ⟨c, rfl⟩, rfl⟩

private theorem mem_segment (e : Segment n) : e ∈ segments n := by
  rcases e with ⟨r, c⟩ | ⟨r, c⟩
  · apply List.mem_append_left
    exact List.mem_map_of_mem (List.mem_flatMap.mpr
      ⟨r, List.mem_ofFn.mpr ⟨r, rfl⟩,
        List.mem_map.mpr ⟨c, List.mem_ofFn.mpr ⟨c, rfl⟩, rfl⟩⟩)
  · apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_flatMap.mpr
      ⟨r, List.mem_ofFn.mpr ⟨r, rfl⟩,
        List.mem_map.mpr ⟨c, List.mem_ofFn.mpr ⟨c, rfl⟩, rfl⟩⟩)

private theorem selected_mem {mv : Assignment n} {r : ClauseRecipe n} {d}
    (h : d ∈ selectedClause mv r) : d ∈ relational mv := by
  simp only [relational, List.mem_append, List.mem_map, List.mem_flatMap]
  cases r with
  | diagonal a =>
    simp [selectedClause] at h
    exact Or.inl (Or.inl (Or.inl ⟨a, mem_cell a, h.symm⟩))
  | cycle a b c second =>
    simp only [selectedClause, Option.mem_toList] at h
    exact Or.inl (Or.inl (Or.inr
      ⟨a, mem_cell a, b, mem_cell b, c, mem_cell c, List.mem_of_getElem? h⟩))
  | direction e =>
    simp [selectedClause] at h
    exact Or.inl (Or.inr ⟨mv.segment e, ⟨e, mem_segment e, rfl⟩, h.symm⟩)
  | noCross e f =>
    exact Or.inr ⟨mv.segment e, ⟨e, mem_segment e, rfl⟩,
      mv.segment f, ⟨f, mem_segment f, rfl⟩, h⟩

theorem selected_unsat_no_valid_stack (mv : Assignment n) (recipes : List (ClauseRecipe n))
    (h : (generateSelected mv recipes).Unsat) : ¬ ∃ below, ValidStack mv below := by
  rintro ⟨below, valid⟩
  classical
  have unsat := (CNF.unsat_relabel_iff (fun {_ _} _ _ eq => number_inj eq)).1 h
  have sat := relational_sat valid
  simp only [CNF.sat_def, CNF.eval, List.all_eq_true] at sat
  have subSat : CNF.Sat (fun ab => decide (below ab.1 ab.2)) (recipes.flatMap (selectedClause mv)) :=
    List.all_eq_true.mpr (fun _ hd => sat _ (selected_mem ((List.mem_flatMap.mp hd).choose_spec).2))
  exact Bool.noConfusion (subSat.symm.trans (unsat _))

/-- Check a parsed LRAT proof directly on the generated formula. -/
def verify (mv : Assignment n) (proof : ByteArray) : Except String Unit :=
  match LRAT.parseLRATProof proof with
  | .error message => .error message
  | .ok actions =>
    if LRAT.check actions (generate mv) then .ok () else .error "LRAT certificate rejected"

theorem verify_no_valid_stack (mv : Assignment n) (proof : ByteArray)
    (h : verify mv proof = .ok ()) : ¬ ∃ below, ValidStack mv below := by
  cases parsed : LRAT.parseLRATProof proof with
  | error message => simp [verify, parsed] at h
  | ok actions =>
    by_cases success : LRAT.check actions (generate mv) = true
    · exact unsat_no_valid_stack mv (LRAT.check_sound actions (generate mv) success)
    · simp [verify, parsed, success] at h

/-- Row-major physical labels, east edge then south edge, with 0 = mountain. -/
def physicalAssignment (n : Nat) (labels : Array Char) : Assignment n where
  horizontalMountain := fun (row, col) =>
    labels[row.val * (2 * n - 1) + 2 * col.val + (if col.val + 1 < n then 1 else 0)]? == some '0'
  verticalMountain := fun (row, col) =>
    labels[row.val * (2 * n - 1) + (if row.val < 2 then 2 * col.val else col.val)]? == some '0'

end MapFolding.OrderCNF

def main (args : List String) : IO UInt32 := do
  let width :: bits :: rest := args
    | IO.eprintln "Usage: OrderCNF WIDTH BITS [PROOF.lrat]"; return 2
  let some n := width.toNat? | IO.eprintln "Expected a natural width"; return 2
  if n == 0 then
    IO.eprintln "Width must be at least 1"
    return 2
  let labels := bits.toList.toArray
  if labels.size != 2 * n + 3 * (n - 1) || !labels.all (fun c => c == '0' || c == '1') then
    IO.eprintln "Expected exactly 2*n + 3*(n-1) physical labels, each 0 or 1"
    return 2
  let mv := MapFolding.OrderCNF.physicalAssignment n labels
  match rest with
  | [] =>
    IO.print (MapFolding.OrderCNF.generate mv).dimacs
    return 0
  | [path] =>
    match MapFolding.OrderCNF.verify mv (← IO.FS.readBinFile path) with
    | .ok () =>
      IO.println "LRAT verified UNSAT for the generated stack formula"
      return 0
    | .error message => IO.eprintln message; return 1
  | _ => IO.eprintln "Usage: OrderCNF WIDTH BITS [PROOF.lrat]"; return 2
