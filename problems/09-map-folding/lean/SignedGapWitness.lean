import MapFolding

/-!
The concrete 3 × 13 witness for the signed comparison relaxation and
the two compatible strip orders. This file certifies feasibility of these
necessary conditions. The full-grid unfolding exclusion is separate.
-/

namespace MapFolding.SignedGapWitness

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- The physical MV labels in the row-major hinge order used by the fixture. -/
def labels : String := "01010001111000001010100111000001010001010010110100011001011000"

private def mountain (i : Nat) : Bool :=
  labels.toList.toArray[i]! == '0'

/-- In the first two physical rows, east hinges and south hinges alternate,
with a south hinge alone at the last column. The bottom row has only east
hinges. A source bit 0 means mountain. -/
def assignment : Assignment 13 where
  horizontalMountain := fun (r, c) =>
    mountain (25 * r.val + 2 * c.val + if c.val < 12 then 1 else 0)
  verticalMountain := fun (r, c) =>
    mountain (if r.val < 2 then 25 * r.val + 2 * c.val else 50 + c.val)

private def cells (n : Nat) : List (Cell n) :=
  (List.finRange 3).flatMap fun row => (List.finRange n).map fun col => (row, col)

private def sourceEncoding (mv : Assignment 13) : List Char :=
  let bit := fun (mountain : Bool) => if mountain then '0' else '1'
  (cells 13).flatMap fun (r, c) =>
    (if h : c.val < 12 then [bit (mv.verticalMountain (r, ⟨c.val, h⟩))] else []) ++
    (if h : r.val < 2 then [bit (mv.horizontalMountain (⟨r.val, h⟩, c))] else [])

/-- Serializing the source assignment returns the supplied 62 raw bits. -/
theorem labels_roundtrip : sourceEncoding assignment = labels.toList := by decide

private theorem mem_cells (c : Cell n) : c ∈ cells n := by
  rcases c with ⟨row, col⟩
  simp only [cells, List.mem_flatMap, List.mem_map]
  exact ⟨row, List.mem_ofFn.mpr ⟨row, rfl⟩, col, List.mem_ofFn.mpr ⟨col, rfl⟩, rfl⟩

private theorem mem_segment (e : Segment n) : e ∈ segments n := by
  cases e with
  | inl e =>
    rcases e with ⟨r, c⟩
    unfold segments
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(r,c), List.mem_flatMap.mpr
      ⟨r, List.mem_ofFn.mpr ⟨r, rfl⟩, List.mem_map.mpr
        ⟨c, List.mem_ofFn.mpr ⟨c, rfl⟩, rfl⟩⟩, rfl⟩)
  | inr e =>
    rcases e with ⟨r, c⟩
    unfold segments
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(r,c), List.mem_flatMap.mpr
      ⟨r, List.mem_ofFn.mpr ⟨r, rfl⟩, List.mem_map.mpr
        ⟨c, List.mem_ofFn.mpr ⟨c, rfl⟩, rfl⟩⟩, rfl⟩)

/-- Odd mountain parity in the four creases at an interior vertex. -/
def oddVertex (mv : Assignment 13) (row : Fin 2) (col : Fin 12) : Bool :=
  let a := mv.verticalMountain (row.castSucc, col)
  let b := mv.verticalMountain (row.succ, col)
  let c := mv.horizontalMountain (row, col.castSucc)
  let d := mv.horizontalMountain (row, col.succ)
  (a != b) != (c != d)

theorem maekawa : ∀ row col, oddVertex assignment row col = true := by
  have h : (List.finRange 2).all (fun r =>
      (List.finRange 12).all (oddVertex assignment r)) = true := by decide
  intro r c
  exact List.all_eq_true.mp (List.all_eq_true.mp h r
    (List.mem_ofFn.mpr ⟨r, rfl⟩)) c (List.mem_ofFn.mpr ⟨c, rfl⟩)

def cellId (c : Cell n) : Nat := c.1.val * n + c.2.val

-- Entries from the fixture's twice_upper_triangle, in row-major cell IDs.
private def upperTriangle : Array (Array Int) := #[
  #[2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1],
  #[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0],
  #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1],
  #[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0, 1, 1, 1, 1, 0, 1, 0],
  #[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0, 1, 2, 2, 1, 0, 2, 1],
  #[2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 0, 0, 1, 2, 2, 1, 0, 2, 1],
  #[2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 0, 0, 1, 2, 2, 1, 0, 2, 1],
  #[0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0],
  #[0, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 0, 1, 1, 0, 1, 2, 2, 2, 1, 1, 1, 2, 2, 0, 0, 2, 0],
  #[2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 2, 2, 0, 0, 2, 0],
  #[0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 2, 2, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0],
  #[0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 2, 2, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0],
  #[1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 2, 0],
  #[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1],
  #[2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0],
  #[0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0],
  #[0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 2, 2, 0, 0, 0, 1, 1, 0, 0, 1, 0],
  #[2, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 1],
  #[2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 1],
  #[2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 0, 0, 0, 2, 2, 0, 0, 2, 1],
  #[0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0, 2, 0],
  #[0, 1, 1, 0, 1, 2, 2, 2, 1, 1, 1, 2, 2, 0, 0, 2, 0],
  #[2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 2, 2, 0, 0, 2, 0],
  #[2, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0],
  #[0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0],
  #[1, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 2, 0],
  #[2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1],
  #[2, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0],
  #[0, 0, 0, 0, 1, 1, 0, 0, 1, 0],
  #[0, 0, 0, 1, 1, 0, 0, 1, 0],
  #[2, 2, 2, 2, 1, 1, 2, 1],
  #[2, 2, 2, 1, 1, 2, 1],
  #[2, 2, 0, 0, 2, 1],
  #[2, 0, 0, 2, 0],
  #[0, 0, 2, 0],
  #[0, 2, 1],
  #[2, 1],
  #[0],
]

/-- Comparisons scaled by two, completed by antisymmetry and diagonal one. -/
def twice (a b : Cell 13) : Int :=
  let i := cellId a
  let j := cellId b
  if i < j then (upperTriangle[i]!)[j - i - 1]!
  else if j < i then 2 - (upperTriangle[j]!)[i - j - 1]!
  else 1

private def triangle (x : Cell n → Cell n → Int) (a b c : Cell n) : Int :=
  x a b + x b c + x c a

private def signed (x : Cell n → Cell n → Int) (a b : Crease n) : Int :=
  x a.lower b.lower - x a.upper b.lower - x a.lower b.upper + x a.upper b.upper

private def checkPairs (x : Cell n → Cell n → Int) : Bool :=
  (cells n).all fun a => (cells n).all fun b => decide (0 ≤ x a b ∧ x a b ≤ 2 ∧ x a b + x b a = 2)

private def checkTriangles (x : Cell n → Cell n → Int) : Bool :=
  (cells n).all fun a => (cells n).all fun b =>
    if cellId a < cellId b then
      (cells n).all fun c =>
        if cellId b < cellId c then decide (2 ≤ triangle x a b c ∧ triangle x a b c ≤ 4)
        else true
    else true

private def checkCreases (mv : Assignment n) (x : Cell n → Cell n → Int) : Bool :=
  let folds := (segments n).map mv.segment
  folds.all (fun e => decide (x e.lower e.upper = 2)) &&
  folds.all (fun e => folds.all fun f => if e.side = f.side then decide (signed x e f = 0) else true)

/-- Full scaled comparison LP, with triangles stated in every orientation. -/
def HalfIntegralWitness (mv : Assignment n) (x : Cell n → Cell n → Int) : Prop :=
  (∀ a b, 0 ≤ x a b ∧ x a b ≤ 2 ∧ x a b + x b a = 2) ∧
  (∀ a b c, 2 ≤ triangle x a b c ∧ triangle x a b c ≤ 4) ∧
  (∀ e, x (mv.segment e).lower (mv.segment e).upper = 2) ∧
  (∀ e f, (mv.segment e).side = (mv.segment f).side → signed x (mv.segment e) (mv.segment f) = 0)

private theorem id_injective {a b : Cell n} (same : cellId a = cellId b) : a = b := by
  rcases a with ⟨r,c⟩
  rcases b with ⟨s,d⟩
  have h := c.isLt
  have h' := d.isLt
  have hrs : r.val = s.val := by
    simp only [cellId] at same
    rcases Nat.lt_trichotomy r.val s.val with lt | eq | gt
    · have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at h
      omega
    · exact eq
    · have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt gt)
      rw [Nat.succ_mul] at h
      omega
  have hcd : c.val = d.val := by simp [cellId, hrs] at same; exact same
  rw [Fin.ext hrs, Fin.ext hcd]

private theorem triangles_of_sorted (x : Cell n → Cell n → Int)
    (recip : ∀ a b, x a b + x b a = 2)
    (sorted : ∀ a b c, cellId a < cellId b → cellId b < cellId c →
      2 ≤ triangle x a b c ∧ triangle x a b c ≤ 4) :
    ∀ a b c, 2 ≤ triangle x a b c ∧ triangle x a b c ≤ 4 := by
  intro a b c
  rcases Nat.lt_trichotomy (cellId a) (cellId b) with ab | ab | ab
  · rcases Nat.lt_trichotomy (cellId b) (cellId c) with bc | bc | bc
    · exact sorted a b c ab bc
    · have eq := id_injective bc
      subst c
      unfold triangle
      have := recip a b
      have := recip b b
      omega
    · rcases Nat.lt_trichotomy (cellId a) (cellId c) with ac | ac | ac
      · have h := sorted a c b ac bc
        unfold triangle at *
        have := recip a b
        have := recip b c
        have := recip c a
        omega
      · have eq := id_injective ac
        subst c
        unfold triangle
        have := recip a b
        have := recip a a
        omega
      · have h := sorted c a b ac ab
        unfold triangle at *
        omega
  · have eq := id_injective ab
    subst b
    unfold triangle
    have := recip a a
    have := recip a c
    omega
  · rcases Nat.lt_trichotomy (cellId a) (cellId c) with ac | ac | ac
    · have h := sorted b a c ab ac
      unfold triangle at *
      have := recip a b
      have := recip b c
      have := recip c a
      omega
    · have eq := id_injective ac
      subst c
      unfold triangle
      have := recip a a
      have := recip a b
      omega
    · rcases Nat.lt_trichotomy (cellId b) (cellId c) with bc | bc | bc
      · have h := sorted b c a bc ac
        unfold triangle at *
        omega
      · have eq := id_injective bc
        subst c
        unfold triangle
        have := recip a b
        have := recip b b
        omega
      · have h := sorted c b a bc ab
        unfold triangle at *
        have := recip a b
        have := recip b c
        have := recip c a
        omega

private theorem of_checks {mv : Assignment n} {x : Cell n → Cell n → Int}
    (hp : checkPairs x = true) (ht : checkTriangles x = true) (he : checkCreases mv x = true) :
    HalfIntegralWitness mv x := by
  have pairs a b := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hp a (mem_cells a)) b (mem_cells b))
  have tri : ∀ a b c, cellId a < cellId b → cellId b < cellId c →
      2 ≤ triangle x a b c ∧ triangle x a b c ≤ 4 := by
    intro a b c ab bc
    have h := List.all_eq_true.mp (List.all_eq_true.mp ht a (mem_cells a)) b (mem_cells b)
    simp only [if_pos ab] at h
    have hc := List.all_eq_true.mp h c (mem_cells c)
    simp only [if_pos bc] at hc
    exact of_decide_eq_true hc
  simp only [checkCreases, Bool.and_eq_true] at he
  obtain ⟨directions, signedZero⟩ := he
  have mem (e : Segment n) : mv.segment e ∈ (segments n).map mv.segment :=
    List.mem_map.mpr ⟨e, mem_segment e, rfl⟩
  refine ⟨pairs, triangles_of_sorted x (fun a b => (pairs a b).2.2) tri, ?_, ?_⟩
  · intro e
    exact of_decide_eq_true (List.all_eq_true.mp directions (mv.segment e) (mem e))
  · intro e f same
    have h := List.all_eq_true.mp (List.all_eq_true.mp signedZero (mv.segment e) (mem e))
      (mv.segment f) (mem f)
    simpa only [if_pos same, decide_eq_true_eq] using h

/-- The concrete grid satisfies every signed comparison inequality over halves. -/
theorem lp_feasible : HalfIntegralWitness assignment twice := by
  exact of_checks (by decide) (by decide) (by decide)

def upperRank (c : Cell 13) : Fin 39 :=
  let rank : Array (Fin 39) := #[2, 3, 0, 9, 8, 7, 10, 25, 22, 16, 19, 18, 17, 1, 4, 13, 12, 5, 6, 11, 24, 23, 15, 20, 21, 14, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
  rank[cellId c]'(by have := c.1.isLt; have := c.2.isLt; change _ < 39; unfold cellId; omega)

def lowerRank (c : Cell 13) : Fin 39 :=
  let rank : Array (Fin 39) := #[26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 1, 2, 15, 12, 5, 6, 11, 22, 21, 18, 19, 20, 17, 0, 3, 14, 13, 4, 7, 10, 23, 24, 9, 8, 25, 16]
  rank[cellId c]'(by have := c.1.isLt; have := c.2.isLt; change _ < 39; unfold cellId; omega)

theorem upper_strip_valid : ValidRestriction assignment upperRank 2 :=
  restriction_of_check _ _ _ (by decide)

theorem lower_strip_valid : ValidRestriction assignment lowerRank 0 :=
  restriction_of_check _ _ _ (by decide)

/-- Both certified orders induce the same comparisons on the whole middle row. -/
theorem same_middle : ∀ a b : Fin 13,
    (upperRank (1, a) < upperRank (1, b)) ↔ (lowerRank (1, a) < lowerRank (1, b)) := by
  have h : (List.finRange 13).all (fun a => (List.finRange 13).all fun b =>
      decide ((upperRank (1,a) < upperRank (1,b)) ↔ (lowerRank (1,a) < lowerRank (1,b)))) =
      true := by decide
  intro a b
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a
    (List.mem_ofFn.mpr ⟨a, rfl⟩)) b (List.mem_ofFn.mpr ⟨b, rfl⟩))

end MapFolding.SignedGapWitness

#print axioms MapFolding.SignedGapWitness.maekawa
#print axioms MapFolding.SignedGapWitness.labels_roundtrip
#print axioms MapFolding.SignedGapWitness.lp_feasible
#print axioms MapFolding.SignedGapWitness.upper_strip_valid
#print axioms MapFolding.SignedGapWitness.lower_strip_valid
#print axioms MapFolding.SignedGapWitness.same_middle
