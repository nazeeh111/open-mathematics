import ResidueGap

namespace PalletLoading

/-- An integral axis-aligned rectangle represented by its lower-left cell and side lengths. -/
structure CellRectangle where
  x : Int
  y : Int
  width : Nat
  height : Nat

private def axisCells (start : Int) (size : Nat) : List Int :=
  (List.range size).map (fun offset : Nat => start + (offset : Int))

private theorem memAxisCells {start z : Int} {size : Nat} :
    z ∈ axisCells start size ↔ start ≤ z ∧ z < start + (size : Int) := by
  simp only [axisCells, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro ⟨h0, h1⟩
    refine ⟨(z - start).toNat, ?_, ?_⟩ <;> omega

private theorem axisNodup (start : Int) (size : Nat) : (axisCells start size).Nodup := by
  change List.Pairwise (· ≠ ·) (axisCells start size)
  rw [axisCells, List.pairwise_map]
  refine List.nodup_range.imp ?_
  intro a b hne heq
  exact hne (by omega)

private def crossCells (xs ys : List Int) : List (Int × Int) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

private theorem memCrossCells {xs ys : List Int} {x y : Int} :
    (x, y) ∈ crossCells xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp only [crossCells, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl, rfl⟩

/-- The list enumerates every unit cell of the rectangle exactly once. -/
def CellRectangle.cells (box : CellRectangle) : List (Int × Int) :=
  crossCells (axisCells box.x box.width) (axisCells box.y box.height)

theorem CellRectangle.memCells (box : CellRectangle) (x y : Int) :
    (x, y) ∈ box.cells ↔ box.x ≤ x ∧ x < box.x + (box.width : Int) ∧
      box.y ≤ y ∧ y < box.y + (box.height : Int) := by
  simp [CellRectangle.cells, memCrossCells, memAxisCells, and_assoc]

private theorem crossNodup (xs ys : List Int) (hx : xs.Nodup) (hy : ys.Nodup) :
    (crossCells xs ys).Nodup := by
  change List.Pairwise (· ≠ ·) (crossCells xs ys)
  rw [crossCells, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro x _
    rw [List.pairwise_map]
    exact hy.imp (by intro a b hab heq; exact hab (congrArg Prod.snd heq))
  · exact hx.imp (by
      intro a b hab u hu v hv heq
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hv
      exact hab (congrArg Prod.fst heq))

private theorem boxNodup (box : CellRectangle) : box.cells.Nodup :=
  crossNodup _ _ (axisNodup _ _) (axisNodup _ _)

def countAxis (m r : Int) (start : Int) (size : Nat) : Nat :=
  (axisCells start size).countP (fun x => decide (x % m = r))

def countCells (m i j : Int) (cells : List (Int × Int)) : Nat :=
  cells.countP (fun c => decide (c.1 % m = i ∧ c.2 % m = j))

private theorem countCross (m i j : Int) (xs ys : List Int) :
    countCells m i j (crossCells xs ys) =
      xs.countP (fun x => decide (x % m = i)) * ys.countP (fun y => decide (y % m = j)) := by
  induction xs with
  | nil => simp [countCells, crossCells]
  | cons x xs ih =>
    unfold countCells at *
    simp only [crossCells, List.flatMap_cons, List.countP_append] at *
    rw [List.countP_map, ih, List.countP_cons]
    by_cases h : x % m = i
    · simp [Function.comp_def, h, Nat.add_mul, Nat.add_comm]
    · simp [Function.comp_def, h]

private theorem countUnique {I : Type} (xs : List I) (hx : xs.Nodup) (p : I → Prop)
    [DecidablePred p] (x : I) (hm : x ∈ xs) (hp : p x)
    (hu : ∀ y ∈ xs, p y → y = x) : xs.countP (fun y => decide (p y)) = 1 := by
  induction xs with
  | nil => simp at hm
  | cons y ys ih =>
    have ⟨hnot, hys⟩ := List.nodup_cons.mp hx
    rw [List.countP_cons]
    by_cases hy : p y
    · have heq := hu y List.mem_cons_self hy
      subst y
      have hzero : ys.countP (fun y => decide (p y)) = 0 := by
        rw [List.countP_eq_zero]
        intro z hz
        have hzn : ¬p z := by
          intro hpz
          have heq := hu z (List.mem_cons_of_mem x hz) hpz
          exact hnot (heq ▸ hz)
        simpa using hzn
      simp [hp, hzero]
    · have hmem : x ∈ ys := by
        rcases List.mem_cons.mp hm with heq | hmem
        · exact False.elim (hy (heq ▸ hp))
        · exact hmem
      have hyu := ih hys hmem (fun z hz => hu z (List.mem_cons_of_mem y hz))
      simp [hy, hyu]

private theorem countFullAxis (m : Nat) (r start : Int) (hr : 0 ≤ r ∧ r < (m : Int)) :
    countAxis m r start m = 1 := by
  obtain ⟨z, ⟨hz0, hzm, hzmod⟩, huniq⟩ :=
    residueOnceInTileSide (start := start) (by omega : 0 < (m : Int)) hr.1 hr.2
  exact countUnique _ (axisNodup _ _) (fun x => x % (m : Int) = r) z
    (memAxisCells.mpr ⟨hz0, hzm⟩) hzmod (fun x hx hxr =>
      huniq x ⟨(memAxisCells.mp hx).1, (memAxisCells.mp hx).2, hxr⟩)

private def occupiedCells (boxes : List CellRectangle) : List (Int × Int) :=
  boxes.flatMap CellRectangle.cells

/-- Exactly the unoccupied cells of the pallet, in pallet order. -/
def uncoveredCells (pallet : CellRectangle) (boxes : List CellRectangle) : List (Int × Int) :=
  pallet.cells.filter (fun c => decide (c ∉ occupiedCells boxes))

private theorem countMemberOne {I : Type} [DecidableEq I]
    (xs : List I) (hx : xs.Nodup) (x : I) (hm : x ∈ xs) : xs.count x = 1 := by
  have h : (fun y : I => y == x) = fun y => decide (y = x) := by
    funext y
    by_cases heq : y = x <;> simp [heq, beq_iff_eq]
  rw [List.count_eq_countP, h]
  exact countUnique xs hx (· = x) x hm rfl (fun _ _ h => h)

private theorem permOfNodupMem {I : Type} [DecidableEq I]
    (xs ys : List I) (hx : xs.Nodup) (hy : ys.Nodup)
    (hmem : ∀ x, x ∈ xs ↔ x ∈ ys) : List.Perm xs ys := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases hm : x ∈ xs
  · rw [countMemberOne xs hx x hm, countMemberOne ys hy x ((hmem x).mp hm)]
  · rw [List.count_eq_zero_of_not_mem hm, List.count_eq_zero_of_not_mem (fun h => hm ((hmem x).mpr h))]

private theorem uncoveredPartition (pallet : CellRectangle) (boxes : List CellRectangle)
    (inside : ∀ b ∈ boxes, ∀ c ∈ b.cells, c ∈ pallet.cells)
    (disjoint : boxes.Pairwise (fun a b => ∀ c ∈ a.cells, c ∉ b.cells)) :
    List.Perm (uncoveredCells pallet boxes ++ occupiedCells boxes) pallet.cells := by
  have ho : (occupiedCells boxes).Nodup := by
    change List.Pairwise (· ≠ ·) (boxes.flatMap CellRectangle.cells)
    rw [List.pairwise_flatMap]
    refine ⟨fun b _ => boxNodup b, disjoint.imp ?_⟩
    intro a b hd u hu v hv heq
    exact hd u hu (heq.symm ▸ hv)
  apply permOfNodupMem
  · change List.Pairwise (· ≠ ·) (uncoveredCells pallet boxes ++ occupiedCells boxes)
    rw [List.pairwise_append]
    refine ⟨(boxNodup pallet).filter _, ho, ?_⟩
    intro u hu v hv heq
    have hnot : u ∉ occupiedCells boxes := by simpa [uncoveredCells] using (List.mem_filter.mp hu).2
    exact hnot (heq.symm ▸ hv)
  · exact boxNodup pallet
  · intro c
    simp only [List.mem_append, uncoveredCells, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨hc, _⟩ | hc)
      · exact hc
      · obtain ⟨b, hb, hcb⟩ := List.mem_flatMap.mp hc
        exact inside b hb c hcb
    · intro hc
      by_cases ho : c ∈ occupiedCells boxes
      · exact Or.inr ho
      · exact Or.inl ⟨hc, ho⟩

private def rowContribution (m : Nat) (box : CellRectangle) (i : Int) : Nat :=
  if box.width = m then 0 else countAxis m i box.x box.width

private def columnContribution (m : Nat) (box : CellRectangle) (j : Int) : Nat :=
  if box.width = m then countAxis m j box.y box.height else 0

private theorem tileResidueContribution (m : Nat) (i j : Int) (box : CellRectangle)
    (hi : 0 ≤ i ∧ i < (m : Int)) (hj : 0 ≤ j ∧ j < (m : Int))
    (orient : box.width = m ∨ box.height = m) :
    countCells m i j box.cells = rowContribution m box i + columnContribution m box j := by
  have htotal : countCells m i j box.cells =
      countAxis m i box.x box.width * countAxis m j box.y box.height := countCross _ _ _ _ _
  rw [htotal]
  by_cases hw : box.width = m
  · have ha : countAxis m i box.x box.width = 1 := by rw [hw, countFullAxis m i box.x hi]
    rw [ha]
    simp [rowContribution, columnContribution, hw]
  · have hh := orient.resolve_left hw
    have ha : countAxis m j box.y box.height = 1 := by rw [hh, countFullAxis m j box.y hj]
    rw [ha]
    simp [rowContribution, columnContribution, hw]

private theorem occupiedResidueContributions (m : Nat) (i j : Int) (boxes : List CellRectangle)
    (hi : 0 ≤ i ∧ i < (m : Int)) (hj : 0 ≤ j ∧ j < (m : Int))
    (orient : ∀ box ∈ boxes, box.width = m ∨ box.height = m) :
    countCells m i j (occupiedCells boxes) =
      (boxes.map (fun box => rowContribution m box i)).sum +
      (boxes.map (fun box => columnContribution m box j)).sum := by
  induction boxes with
  | nil => simp [occupiedCells, countCells]
  | cons box boxes ih =>
    have hc := tileResidueContribution m i j box hi hj (orient box List.mem_cons_self)
    have ht := ih (fun b hb => orient b (List.mem_cons_of_mem box hb))
    simp only [List.map_cons, List.sum_cons]
    have htotal : countCells m i j (occupiedCells (box :: boxes)) =
        countCells m i j box.cells + countCells m i j (occupiedCells boxes) := by
      simp [occupiedCells, countCells]
    rw [htotal, hc, ht]
    omega

/-- Integral rectangle placements induce the product-minus-additive residue table. The two
subtracted functions are the totals from the two tile orientations, separately by each axis. -/
theorem residueWasteFromIntegralRectangles (pallet : CellRectangle) (boxes : List CellRectangle) (m : Nat)
    (inside : ∀ b ∈ boxes, ∀ c ∈ b.cells, c ∈ pallet.cells)
    (disjoint : boxes.Pairwise (fun a b => ∀ c ∈ a.cells, c ∉ b.cells))
    (orient : ∀ b ∈ boxes, b.width = m ∨ b.height = m) :
    ∃ p q : Int → Int, ∀ i j, 0 ≤ i → i < (m : Int) → 0 ≤ j → j < (m : Int) →
      (countCells m i j (uncoveredCells pallet boxes) : Int) =
        (countAxis m i pallet.x pallet.width : Int) * (countAxis m j pallet.y pallet.height : Int) -
          p i - q j := by
  refine ⟨fun i => (boxes.map (fun box => rowContribution m box i)).sum,
    fun j => (boxes.map (fun box => columnContribution m box j)).sum, ?_⟩
  intro i j hi him hj hjm
  have hpart := (uncoveredPartition pallet boxes inside disjoint).countP_eq
    (fun c => decide (c.1 % (m : Int) = i ∧ c.2 % (m : Int) = j))
  simp only [List.countP_append] at hpart
  change countCells m i j (uncoveredCells pallet boxes) +
    countCells m i j (occupiedCells boxes) = countCells m i j pallet.cells at hpart
  have hbox : countCells m i j pallet.cells =
      countAxis m i pallet.x pallet.width * countAxis m j pallet.y pallet.height :=
    countCross _ _ _ _ _
  rw [hbox, occupiedResidueContributions m i j boxes ⟨hi, him⟩ ⟨hj, hjm⟩ orient] at hpart
  have hcast := congrArg (fun n : Nat => (n : Int)) hpart
  simp only [Int.natCast_add, Int.natCast_mul] at hcast
  dsimp only
  omega


/-- The usual coordinate containment inequalities imply containment of the enumerated cells. -/
theorem CellRectangle.cellsContainedOfBounds {pallet box : CellRectangle}
    (h : pallet.x ≤ box.x ∧ pallet.y ≤ box.y ∧
      box.x + (box.width : Int) ≤ pallet.x + (pallet.width : Int) ∧
      box.y + (box.height : Int) ≤ pallet.y + (pallet.height : Int)) :
    ∀ c ∈ box.cells, c ∈ pallet.cells := by
  rintro ⟨x, y⟩ hc
  rw [box.memCells] at hc
  rw [pallet.memCells]
  omega

/-- The four geometric separation alternatives imply disjoint integral cell sets. -/
theorem CellRectangle.cellsDisjointOfSeparation {a b : CellRectangle}
    (h : a.x + (a.width : Int) ≤ b.x ∨ b.x + (b.width : Int) ≤ a.x ∨
      a.y + (a.height : Int) ≤ b.y ∨ b.y + (b.height : Int) ≤ a.y) :
    ∀ c ∈ a.cells, c ∉ b.cells := by
  rintro ⟨x, y⟩ ha hb
  rw [a.memCells] at ha
  rw [b.memCells] at hb
  rcases h with h | h | h | h <;> omega

/-- Coordinate containment and separation of integral tile placements suffice for
the residue-table decomposition. -/
theorem residueWasteFromCoordinates (pallet : CellRectangle) (boxes : List CellRectangle) (m : Nat)
    (inside : ∀ box ∈ boxes, pallet.x ≤ box.x ∧ pallet.y ≤ box.y ∧
      box.x + (box.width : Int) ≤ pallet.x + (pallet.width : Int) ∧
      box.y + (box.height : Int) ≤ pallet.y + (pallet.height : Int))
    (separated : boxes.Pairwise (fun a b => a.x + (a.width : Int) ≤ b.x ∨ b.x + (b.width : Int) ≤ a.x ∨
      a.y + (a.height : Int) ≤ b.y ∨ b.y + (b.height : Int) ≤ a.y))
    (orient : ∀ b ∈ boxes, b.width = m ∨ b.height = m) :
    ∃ p q : Int → Int, ∀ i j, 0 ≤ i → i < (m : Int) → 0 ≤ j → j < (m : Int) →
      (countCells m i j (uncoveredCells pallet boxes) : Int) =
        (countAxis m i pallet.x pallet.width : Int) * (countAxis m j pallet.y pallet.height : Int) -
          p i - q j :=
  residueWasteFromIntegralRectangles pallet boxes m
    (fun box hbox => CellRectangle.cellsContainedOfBounds (inside box hbox))
    (separated.imp (fun h => CellRectangle.cellsDisjointOfSeparation h)) orient

#print axioms residueWasteFromCoordinates

end PalletLoading
