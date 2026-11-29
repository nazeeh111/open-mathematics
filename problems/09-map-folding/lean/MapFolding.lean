import Std

/-!
A rank verifier for the static layer-order model of Morgan, *Map Folding*
(2012), §1.1.1 and §1.1.3, https://hdl.handle.net/1721.1/77030.
The theorem below concerns the combinatorial model on a fully creased
three-row grid. The geometric characterization is the starting point.
-/

namespace MapFolding

/-- A zero-based row and column. -/
abbrev Cell (n : Nat) := Fin 3 × Fin n

/-- Internal horizontal and vertical unit crease segments. -/
abbrev HCrease (n : Nat) := Fin 2 × Fin n
abbrev VCrease (n : Nat) := Fin 3 × Fin (n - 1)

inductive Side where
  | top | bottom | left | right
  deriving DecidableEq

/-- Each internal segment has a prescribed label, with true standing for mountain. -/
structure Assignment (n : Nat) where
  horizontalMountain : HCrease n → Bool
  verticalMountain : VCrease n → Bool

structure Crease (n : Nat) where
  lower : Cell n
  upper : Cell n
  side : Side

private def direct (a b : Cell n) (side : Side) (mountain : Bool) : Crease n :=
  if (a.1.val + a.2.val) % 2 == 0 then
    if mountain then ⟨a, b, side⟩ else ⟨b, a, side⟩
  else
    if mountain then ⟨b, a, side⟩ else ⟨a, b, side⟩

def Assignment.horizontal (mv : Assignment n) (e : HCrease n) : Crease n :=
  let (row, col) := e
  let side := if row.val % 2 == 0 then Side.bottom else Side.top
  direct (row.castSucc, col) (row.succ, col) side (mv.horizontalMountain e)

def Assignment.vertical (mv : Assignment n) (e : VCrease n) : Crease n :=
  let (row, col) := e
  let side := if col.val % 2 == 0 then Side.right else Side.left
  let nextCol : Fin n := ⟨col.val + 1, by have := col.isLt; omega⟩
  let prevCol : Fin n := ⟨col.val, by have := col.isLt; omega⟩
  direct (row, prevCol) (row, nextCol) side (mv.verticalMountain e)

private def grid (rows cols : Nat) : List (Fin rows × Fin cols) :=
  (List.finRange rows).flatMap fun row => (List.finRange cols).map fun col => (row, col)

private theorem mem_grid (c : Fin rows × Fin cols) : c ∈ grid rows cols := by
  rcases c with ⟨row, col⟩
  simp only [grid, List.mem_flatMap, List.mem_map]
  exact ⟨row, List.mem_ofFn.mpr ⟨row, rfl⟩, col, List.mem_ofFn.mpr ⟨col, rfl⟩, rfl⟩

private theorem length_grid (rows cols : Nat) : (grid rows cols).length = rows * cols := by
  rw [grid, List.length_flatMap]
  simp [List.map_const']

abbrev Segment (n : Nat) := HCrease n ⊕ VCrease n

def Assignment.segment (mv : Assignment n) : Segment n → Crease n
  | .inl e => mv.horizontal e
  | .inr e => mv.vertical e

def segments (n : Nat) : List (Segment n) :=
  (grid 2 n).map Sum.inl ++ (grid 3 (n - 1)).map Sum.inr

private theorem mem_segments (e : Segment n) : e ∈ segments n := by
  cases e <;> simp [segments, mem_grid]

theorem segment_count (n : Nat) : (segments n).length = 2 * n + 3 * (n - 1) := by
  simp [segments, length_grid]

def Alternates (below : Cell n → Cell n → Prop) (e f : Crease n) : Prop :=
  (below e.lower f.lower ∧ below f.lower e.upper ∧ below e.upper f.upper) ∨
  (below f.lower e.lower ∧ below e.lower f.upper ∧ below f.upper e.upper)

private instance (below : Cell n → Cell n → Prop) [DecidableRel below]
    (e f : Crease n) : Decidable (Alternates below e f) := by
  unfold Alternates
  infer_instance

def ValidStack (mv : Assignment n) (below : Cell n → Cell n → Prop) : Prop :=
  (∀ c, ¬ below c c) ∧
  (∀ ⦃a b c⦄, below a b → below b c → below a c) ∧
  (∀ a b, a ≠ b → below a b ∨ below b a) ∧
  (∀ e, below (mv.segment e).lower (mv.segment e).upper) ∧
  (∀ e f, (mv.segment e).side = (mv.segment f).side →
    ¬ Alternates below (mv.segment e) (mv.segment f))

/-- Ranks count from the bottom. The checker scans cell pairs and crease pairs. -/
def check (mv : Assignment n) (rank : Cell n → Fin (3 * n)) : Bool :=
  let cells := grid 3 n
  let folds := (segments n).map mv.segment
  let below := fun a b => rank a < rank b
  cells.all (fun a => cells.all fun b => decide (rank a = rank b → a = b)) &&
  folds.all (fun e => decide (below e.lower e.upper)) &&
  folds.all (fun e => folds.all fun f =>
    decide (e.side = f.side → ¬ Alternates below e f))

theorem check_iff (mv : Assignment n) (rank : Cell n → Fin (3 * n)) :
    check mv rank = true ↔ ValidStack mv (fun a b => rank a < rank b) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    mem_grid, List.mem_map, mem_segments, true_and, forall_const, true_implies]
  constructor
  · rintro ⟨⟨injective, respects⟩, noncross⟩
    refine ⟨fun c => Nat.lt_irrefl (rank c).val, fun {_ _ _} h₁ h₂ => Nat.lt_trans h₁ h₂,
      ?_, ?_, ?_⟩
    · intro a b different
      rcases Nat.lt_trichotomy (rank a).val (rank b).val with h | h | h
      · exact Or.inl h
      · exact False.elim (different (injective a b (Fin.ext h)))
      · exact Or.inr h
    · intro e
      exact respects _ ⟨e, rfl⟩
    · intro e f same
      exact noncross _ ⟨e, rfl⟩ _ ⟨f, rfl⟩ same
  · rintro ⟨_, _, total, respects, noncross⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b equalRanks
      by_cases different : a ≠ b
      · exfalso
        have h : rank a < rank b ∨ rank b < rank a := total a b different
        rw [equalRanks] at h
        exact h.elim (Nat.lt_irrefl (rank b).val) (Nat.lt_irrefl (rank b).val)
      · exact Classical.not_not.mp different
    · rintro e ⟨i, rfl⟩
      exact respects i
    · rintro e ⟨i, rfl⟩ f ⟨j, rfl⟩
      exact noncross i j

private theorem strict_count {xs : List α} {p q : α → Bool}
    (includes : ∀ x ∈ xs, p x → q x) (witness : ∃ x ∈ xs, q x ∧ ¬ p x) :
    xs.countP p < xs.countP q := by
  have same : (xs.filter q).countP p = xs.countP p :=
    calc
      (xs.filter q).countP p = xs.countP (fun x => p x && q x) := List.countP_filter
      _ = xs.countP p := List.countP_congr fun x hx => by
        by_cases hp : p x <;> simp [hp, includes x hx]
  rw [← same, List.countP_eq_length_filter (p := q), List.countP_eq_length_filter (p := p)]
  apply (List.length_filter_lt_length_iff_exists).2
  obtain ⟨x, hx, hq, hp⟩ := witness
  exact ⟨x, List.mem_filter.mpr ⟨hx, hq⟩, hp⟩

/-- Every strict total stack order admits bounded integer ranks. -/
theorem exists_rank_iff_validStack (mv : Assignment n) :
    (∃ rank, check mv rank = true) ↔ ∃ below, ValidStack mv below := by
  constructor
  · rintro ⟨rank, h⟩
    exact ⟨_, (check_iff mv rank).mp h⟩
  · rintro ⟨below, valid⟩
    classical
    let cells := grid 3 n
    let pred (c : Cell n) (x : Cell n) := decide (below x c)
    let rank (c : Cell n) : Fin (3 * n) := ⟨cells.countP (pred c), by
      have h : (cells.filter (pred c)).length < cells.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨c, mem_grid c, by simpa [pred] using valid.1 c⟩
      simpa [cells, length_grid, List.countP_eq_length_filter] using h⟩
    have preserves {a b : Cell n} (hab : below a b) : rank a < rank b := by
      apply strict_count
      · intro x _ hx
        simpa [pred] using valid.2.1 (by simpa [pred] using hx) hab
      · exact ⟨a, mem_grid a, by simpa [pred] using hab,
          by simpa [pred] using valid.1 a⟩
    have reflects {a b : Cell n} (hab : rank a < rank b) : below a b := by
      have ne : a ≠ b := fun eq => by subst b; exact Nat.lt_irrefl _ hab
      rcases valid.2.2.1 a b ne with h | h
      · exact h
      · exact False.elim (Nat.lt_asymm hab (preserves h))
    have orders : (fun a b => rank a < rank b) = below := by
      funext a b
      exact propext ⟨reflects, preserves⟩
    exact ⟨rank, (check_iff mv rank).mpr (orders.symm ▸ valid)⟩

/-- The common-middle-order counterexample, with zero-based row and column. -/
def stripCounterexample : Assignment 4 where
  horizontalMountain := fun e => [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3)].contains e
  verticalMountain := fun e => [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)].contains e

def counterexampleRank (c : Cell 4) : Fin 12 :=
  let ranks : Array (Fin 12) := #[8, 7, 0, 1, 9, 6, 5, 2, 10, 11, 4, 3]
  ranks[4 * c.1.val + c.2.val]' (by have := c.1.isLt; have := c.2.isLt; change _ < 12; omega)

def retained (removed : Fin 3) (e : Crease n) : Prop :=
  e.lower.1 ≠ removed ∧ e.upper.1 ≠ removed

private instance (removed : Fin 3) (e : Crease n) : Decidable (retained removed e) := by
  unfold retained
  infer_instance

def checkRestriction (mv : Assignment n) (rank : Cell n → Fin (3 * n))
    (removed : Fin 3) : Bool :=
  let folds := ((segments n).map mv.segment).filter fun e => decide (retained removed e)
  let below := fun a b => rank a < rank b
  (grid 3 n).all (fun a => (grid 3 n).all fun b => decide (rank a = rank b → a = b)) &&
  folds.all (fun e => decide (below e.lower e.upper)) &&
  folds.all (fun e => folds.all fun f =>
    decide (e.side = f.side → ¬ Alternates below e f))

def ValidRestriction (mv : Assignment n) (rank : Cell n → Fin (3 * n))
    (removed : Fin 3) : Prop :=
    (∀ a b, rank a = rank b → a = b) ∧
    (∀ e, retained removed (mv.segment e) → rank (mv.segment e).lower < rank (mv.segment e).upper) ∧
    (∀ e f, retained removed (mv.segment e) → retained removed (mv.segment f) →
      (mv.segment e).side = (mv.segment f).side →
      ¬ Alternates (fun a b => rank a < rank b) (mv.segment e) (mv.segment f))

theorem restriction_of_check (mv : Assignment n) (rank : Cell n → Fin (3 * n))
    (removed : Fin 3) (checks : checkRestriction mv rank removed = true) :
    ValidRestriction mv rank removed := by
  simp only [checkRestriction, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
    List.mem_map, mem_segments, mem_grid, true_and, true_implies, decide_eq_true_eq] at checks
  refine ⟨checks.1.1, ?_, ?_⟩
  · intro e kept
    exact checks.1.2 _ ⟨⟨e, rfl⟩, kept⟩
  · intro e f keptE keptF same
    exact checks.2 _ ⟨⟨e, rfl⟩, keptE⟩ _ ⟨⟨f, rfl⟩, keptF⟩ same

/-- One injective rank order simultaneously gives valid orders on both two-row
restrictions. In particular, they induce the same order on the middle row. -/
theorem stripCounterexample_restrictions :
    ValidRestriction stripCounterexample counterexampleRank 0 ∧
    ValidRestriction stripCounterexample counterexampleRank 2 := by
  exact ⟨restriction_of_check _ _ _ (by decide), restriction_of_check _ _ _ (by decide)⟩

/-- The full grid has no order. The directed creases force
2 < 3 < 7 < 11 < 10 < 6 < 5 < 1 < 0 < 4 < 8 < 9
in row-major IDs. The creases 2--1 and 10--9 then alternate. -/
theorem stripCounterexample_no_stack :
    ¬ ∃ below, ValidStack stripCounterexample below := by
  rintro ⟨below, _, trans, _, respects, noncross⟩
  have h23 : below (0, 2) (0, 3) := respects (.inr (0, 2))
  have h37 : below (0, 3) (1, 3) := respects (.inl (0, 3))
  have h7_11 : below (1, 3) (2, 3) := respects (.inl (1, 3))
  have h11_10 : below (2, 3) (2, 2) := respects (.inr (2, 2))
  have h10_6 : below (2, 2) (1, 2) := respects (.inl (1, 2))
  have h65 : below (1, 2) (1, 1) := respects (.inr (1, 1))
  have h51 : below (1, 1) (0, 1) := respects (.inl (0, 1))
  have h10 : below (0, 1) (0, 0) := respects (.inr (0, 0))
  have h04 : below (0, 0) (1, 0) := respects (.inl (0, 0))
  have h48 : below (1, 0) (2, 0) := respects (.inl (1, 0))
  have h89 : below (2, 0) (2, 1) := respects (.inr (2, 0))
  exact noncross (.inr (0, 1)) (.inr (2, 1)) rfl (Or.inl
    ⟨trans h23 (trans h37 (trans h7_11 h11_10)), trans h10_6 (trans h65 h51),
      trans h10 (trans h04 (trans h48 h89))⟩)

end MapFolding
