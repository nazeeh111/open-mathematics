import MapFolding

namespace MapFolding

/-- The 3×6 common-middle-order witness that survives the order propagation test. -/
def propagationObstruction : Assignment 6 where
  horizontalMountain := fun e =>
    [(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5)].contains e
  verticalMountain := fun e =>
    [(0, 0), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 4)].contains e

/-- Ranks in row-major cell order, obtained by merging the two strip lists
along their common middle-row order. -/
def obstructionRank (c : Cell 6) : Fin 18 :=
  let ranks : Array (Fin 18) := #[8, 15, 16, 7, 4, 5, 11, 14, 17, 0, 3, 6, 12, 13, 10, 1, 2, 9]
  ranks[6 * c.1.val + c.2.val]' (by have := c.1.isLt; have := c.2.isLt; change _ < 18; omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem propagationObstruction_restrictions :
    ValidRestriction propagationObstruction obstructionRank 0 ∧
    ValidRestriction propagationObstruction obstructionRank 2 := by
  exact ⟨restriction_of_check _ _ _ (by decide), restriction_of_check _ _ _ (by decide)⟩

/-- The relevant directions and same-side constraints are inconsistent. -/
private theorem constraints_unsat
    {r1 r2 r3 r4 r5 r6 r7 r8 r10 r11 r12 r13 r14 r15 r16 r17 : Nat}
    (edge_1_2 : r1 < r2)
    (edge_2_8 : r2 < r8)
    (edge_3_2 : r3 < r2)
    (edge_4_3 : r4 < r3)
    (edge_4_5 : r4 < r5)
    (edge_5_11 : r5 < r11)
    (edge_6_7 : r6 < r7)
    (edge_6_12 : r6 < r12)
    (edge_7_1 : r7 < r1)
    (edge_7_8 : r7 < r8)
    (edge_10_4 : r10 < r4)
    (edge_11_17 : r11 < r17)
    (edge_12_13 : r12 < r13)
    (edge_13_7 : r13 < r7)
    (edge_14_13 : r14 < r13)
    (edge_15_14 : r15 < r14)
    (edge_15_16 : r15 < r16)
    (edge_16_10 : r16 < r10)
    (edge_16_17 : r16 < r17)
    (distinct_3_6 : r3 ≠ r6)
    (distinct_3_7 : r3 ≠ r7)
    (distinct_3_8 : r3 ≠ r8)
    (distinct_3_13 : r3 ≠ r13)
    (distinct_3_14 : r3 ≠ r14)
    (distinct_3_15 : r3 ≠ r15)
    (distinct_4_7 : r4 ≠ r7)
    (distinct_4_8 : r4 ≠ r8)
    (distinct_4_13 : r4 ≠ r13)
    (distinct_4_14 : r4 ≠ r14)
    (distinct_6_16 : r6 ≠ r16)
    (distinct_6_17 : r6 ≠ r17)
    (distinct_7_15 : r7 ≠ r15)
    (distinct_7_16 : r7 ≠ r16)
    (distinct_7_17 : r7 ≠ r17)
    (distinct_8_15 : r8 ≠ r15)
    (distinct_8_16 : r8 ≠ r16)
    (distinct_13_15 : r13 ≠ r15)
    (distinct_13_16 : r13 ≠ r16)
    (distinct_14_15 : r14 ≠ r15)
    (distinct_14_16 : r14 ≠ r16)
    (distinct_14_17 : r14 ≠ r17)
    (distinct_15_16 : r15 ≠ r16)
    (distinct_15_17 : r15 ≠ r17)
    (side_0 : ¬ ((r3 < r6 ∧ r6 < r2 ∧ r2 < r7) ∨
        (r6 < r3 ∧ r3 < r7 ∧ r7 < r2)))
    (side_1 : ¬ ((r3 < r15 ∧ r15 < r2 ∧ r2 < r14) ∨
        (r15 < r3 ∧ r3 < r14 ∧ r14 < r2)))
    (side_2 : ¬ ((r4 < r7 ∧ r7 < r3 ∧ r3 < r8) ∨
        (r7 < r4 ∧ r4 < r8 ∧ r8 < r3)))
    (side_3 : ¬ ((r4 < r14 ∧ r14 < r3 ∧ r3 < r13) ∨
        (r14 < r4 ∧ r4 < r13 ∧ r13 < r3)))
    (side_4 : ¬ ((r6 < r16 ∧ r16 < r7 ∧ r7 < r17) ∨
        (r16 < r6 ∧ r6 < r17 ∧ r17 < r7)))
    (side_5 : ¬ ((r7 < r15 ∧ r15 < r8 ∧ r8 < r16) ∨
        (r15 < r7 ∧ r7 < r16 ∧ r16 < r8)))
    (side_6 : ¬ ((r14 < r15 ∧ r15 < r13 ∧ r13 < r16) ∨
        (r15 < r14 ∧ r14 < r16 ∧ r16 < r13)))
    (side_7 : ¬ ((r15 < r16 ∧ r16 < r14 ∧ r14 < r17) ∨
        (r16 < r15 ∧ r15 < r17 ∧ r17 < r14)))
    : False := by
  -- Each step uses the directed inequalities and a single same-side hinge pair.
  rcases Nat.lt_trichotomy r3 r7 with branch | eq | branch
  · have forced_3_6 : r3 < r6 := by
      clear side_1 side_2 side_3 side_4 side_5 side_6 side_7
      omega
    have forced_14_3 : r14 < r3 := by
      clear side_0 side_2 side_3 side_4 side_5 side_6 side_7
      omega
    have forced_14_4 : r14 < r4 := by
      clear side_0 side_1 side_2 side_4 side_5 side_6 side_7
      omega
    have forced_16_14 : r16 < r14 := by
      clear side_0 side_1 side_2 side_3 side_4 side_5 side_7
      omega
    clear side_0 side_1 side_2 side_3 side_4 side_5 side_6
    omega
  · exact distinct_3_7 eq
  · have forced_7_4 : r7 < r4 := by
      clear side_0 side_1 side_3 side_4 side_5 side_6 side_7
      omega
    have forced_16_7 : r16 < r7 := by
      clear side_0 side_1 side_2 side_3 side_4 side_6 side_7
      omega
    have forced_16_6 : r16 < r6 := by
      clear side_0 side_1 side_2 side_3 side_5 side_6 side_7
      omega
    have forced_14_16 : r14 < r16 := by
      clear side_0 side_1 side_2 side_3 side_4 side_5 side_6
      omega
    clear side_0 side_1 side_2 side_3 side_4 side_5 side_7
    omega

theorem propagationObstruction_no_stack :
    ¬ ∃ below, ValidStack propagationObstruction below := by
  intro existsStack
  obtain ⟨rank, accepted⟩ := (exists_rank_iff_validStack _).mpr existsStack
  have order := (check_iff _ _).mp accepted
  let b (c : Cell 6) : Nat := (rank c).val
  have convert (x y : Cell 6) : b x < b y ↔ rank x < rank y := Iff.rfl
  have neq (x y : Cell 6) (h : x ≠ y) : b x ≠ b y := by
    intro equal
    obtain lt | gt := order.2.2.1 x y h
    · have lt := (convert x y).mpr lt
      rw [equal] at lt
      exact Nat.lt_irrefl _ lt
    · have gt := (convert y x).mpr gt
      rw [equal] at gt
      exact Nat.lt_irrefl _ gt
  apply constraints_unsat
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (0, 1)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inl (0, 2)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (0, 2)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (0, 3)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (0, 4)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inl (0, 5)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (1, 0)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inl (1, 0)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inl (0, 1)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (1, 1)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inl (0, 4)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inl (1, 5)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (2, 0)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inl (1, 1)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (2, 1)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (2, 2)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (2, 3)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inl (1, 4)))
  · exact (convert _ _).mpr (order.2.2.2.1 (.inr (2, 4)))
  · exact neq (0, 3) (1, 0) (by decide)
  · exact neq (0, 3) (1, 1) (by decide)
  · exact neq (0, 3) (1, 2) (by decide)
  · exact neq (0, 3) (2, 1) (by decide)
  · exact neq (0, 3) (2, 2) (by decide)
  · exact neq (0, 3) (2, 3) (by decide)
  · exact neq (0, 4) (1, 1) (by decide)
  · exact neq (0, 4) (1, 2) (by decide)
  · exact neq (0, 4) (2, 1) (by decide)
  · exact neq (0, 4) (2, 2) (by decide)
  · exact neq (1, 0) (2, 4) (by decide)
  · exact neq (1, 0) (2, 5) (by decide)
  · exact neq (1, 1) (2, 3) (by decide)
  · exact neq (1, 1) (2, 4) (by decide)
  · exact neq (1, 1) (2, 5) (by decide)
  · exact neq (1, 2) (2, 3) (by decide)
  · exact neq (1, 2) (2, 4) (by decide)
  · exact neq (2, 1) (2, 3) (by decide)
  · exact neq (2, 1) (2, 4) (by decide)
  · exact neq (2, 2) (2, 3) (by decide)
  · exact neq (2, 2) (2, 4) (by decide)
  · exact neq (2, 2) (2, 5) (by decide)
  · exact neq (2, 3) (2, 4) (by decide)
  · exact neq (2, 3) (2, 5) (by decide)
  · intro crossing
    apply order.2.2.2.2 (.inr (0, 2)) (.inr (1, 0)) rfl
    exact crossing
  · intro crossing
    apply order.2.2.2.2 (.inr (0, 2)) (.inr (2, 2)) rfl
    exact crossing
  · intro crossing
    apply order.2.2.2.2 (.inr (0, 3)) (.inr (1, 1)) rfl
    exact crossing
  · intro crossing
    apply order.2.2.2.2 (.inr (0, 3)) (.inr (2, 1)) rfl
    exact crossing
  · intro crossing
    apply order.2.2.2.2 (.inr (1, 0)) (.inr (2, 4)) rfl
    exact crossing
  · intro crossing
    apply order.2.2.2.2 (.inr (1, 1)) (.inr (2, 3)) rfl
    exact crossing
  · intro crossing
    apply order.2.2.2.2 (.inr (2, 1)) (.inr (2, 3)) rfl
    exact crossing
  · intro crossing
    apply order.2.2.2.2 (.inr (2, 2)) (.inr (2, 4)) rfl
    exact crossing

private def cellId (c : Cell 6) : Nat := 6 * c.1.val + c.2.val

private def known (a b : Nat) : Bool :=
  let rows := #[12742, 260, 256, 260, 133420, 133376, 12678, 262, 0,
    261631, 133566, 131328, 8582, 390, 8590, 224702, 134590, 256]
  rows[a]!.testBit b

private def comparisons (order : List Nat) : List (Nat × Nat) :=
  match order with
  | [] => []
  | first :: rest => rest.map (fun next => (first, next)) ++ comparisons rest

private def stablePair (e f : Crease 6) : Bool :=
  if e.side ≠ f.side ∨ (e.lower = f.lower ∧ e.upper = f.upper) then true
  else
    let (a, b, c, d) := (cellId e.lower, cellId e.upper, cellId f.lower, cellId f.upper)
    let options := [[a, b, c, d], [c, d, a, b], [a, c, d, b], [c, a, b, d]].map comparisons
    let surviving := options.filter fun group => group.all fun (x, y) => !known y x
    match surviving with
    | [] => false
    | first :: rest =>
      first.all fun pair => !(rest.all fun group => group.contains pair) || known pair.1 pair.2

/-- Check that the given comparison relation is irreflexive and transitive,
contains the directed creases, and survives every individual same-side rule
without acquiring another comparison. -/
def propagationStable : Bool :=
  let ids := List.range 18
  let folds := (segments 6).map propagationObstruction.segment
  (ids.foldl (fun count a => count + ids.countP (known a)) 0 == 97) &&
  ids.all (fun a => !known a a) &&
  ids.all (fun a => ids.all fun b => ids.all fun c => !known a b || !known b c || known a c) &&
  folds.all (fun e => known (cellId e.lower) (cellId e.upper)) &&
  folds.all (fun e => folds.all fun f => stablePair e f)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem propagationObstruction_stable : propagationStable = true := by decide

end MapFolding
