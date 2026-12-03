import OrderCNF
import SignedHinges

/-! Positive half of the concrete balanced-pair gap. The source fixture has
word SSSSESSNNWNNN and two 28-cell orders. The 42-cell orders below insert
C_j immediately before B_j at even j and immediately after it at odd j.
Every assertion uses the physical assignment and its actual source segments.
This file makes no assertion of foldability of either individual order. -/
namespace MapFolding.BalancedGapWitness

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Row-major source labels, east then south, with zero meaning mountain. -/
def labels : String :=
  "1111111111000010101001010110000000010101000001010101001111000110000"

def assignment : Assignment 14 :=
  OrderCNF.physicalAssignment 14 labels.toList.toArray

def order₁ : Array Nat := #[40,26,38,24,23,37,9,3,17,31,32,18,6,34,20,19,33,5,4,21,35,7,10,1,15,29,12,13,28,14,0,11,30,16,2,8,36,22,25,39,27,41]
def order₂ : Array Nat := #[1,3,6,34,20,40,26,12,17,31,15,29,28,14,30,16,13,27,41,32,18,21,35,7,38,24,23,37,9,8,36,22,10,11,25,39,19,33,5,4,2,0]

private def ranks₁ : Array Nat := #[30,23,34,7,18,17,12,21,35,6,22,31,26,27,29,24,33,8,11,15,14,19,37,4,3,38,1,40,28,25,32,9,10,16,13,20,36,5,2,39,0,41]
private def ranks₂ : Array Nat := #[41,0,40,1,39,38,2,23,29,28,32,33,7,16,13,10,15,8,20,36,4,21,31,26,25,34,6,17,12,11,14,9,19,37,3,22,30,27,24,35,5,18]

def cellId (c : Cell 14) : Nat := 14*c.1.val+c.2.val
def rank₁ (c : Cell 14) : Nat := ranks₁[cellId c]!
def rank₂ (c : Cell 14) : Nat := ranks₂[cellId c]!

private def cells : List (Cell 14) :=
  (List.finRange 3).flatMap fun row => (List.finRange 14).map fun col => (row,col)

private theorem mem_cells (c : Cell 14) : c ∈ cells := by
  rcases c with ⟨row,col⟩
  simp only [cells, List.mem_flatMap, List.mem_map]
  exact ⟨row, List.mem_ofFn.mpr ⟨row,rfl⟩, col, List.mem_ofFn.mpr ⟨col,rfl⟩, rfl⟩

private theorem mem_segment (e : Segment 14) : e ∈ segments 14 := by
  cases e with
  | inl e =>
    rcases e with ⟨r,c⟩
    unfold segments
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(r,c), List.mem_flatMap.mpr
      ⟨r, List.mem_ofFn.mpr ⟨r,rfl⟩, List.mem_map.mpr
        ⟨c, List.mem_ofFn.mpr ⟨c,rfl⟩,rfl⟩⟩,rfl⟩)
  | inr e =>
    rcases e with ⟨r,c⟩
    unfold segments
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(r,c), List.mem_flatMap.mpr
      ⟨r, List.mem_ofFn.mpr ⟨r,rfl⟩, List.mem_map.mpr
        ⟨c, List.mem_ofFn.mpr ⟨c,rfl⟩,rfl⟩⟩,rfl⟩)

/-- A bounded injective rank assignment respecting every physical crease. -/
def TopologicalRank (rank : Cell 14 → Nat) : Prop :=
  (∀ c, rank c < 42) ∧
  (∀ a b, rank a = rank b → a = b) ∧
  (∀ e, rank (assignment.segment e).lower < rank (assignment.segment e).upper)

private def checkRank (rank : Cell 14 → Nat) : Bool :=
  cells.all (fun c => decide (rank c < 42)) &&
  cells.all (fun a => cells.all fun b => decide (rank a = rank b → a = b)) &&
  (segments 14).all (fun e => decide
    (rank (assignment.segment e).lower < rank (assignment.segment e).upper))

private theorem checked_rank (rank : Cell 14 → Nat) (h : checkRank rank = true) :
    TopologicalRank rank := by
  simp only [checkRank, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun c => h.1.1 c (mem_cells c),
    fun a b => h.1.2 a (mem_cells a) b (mem_cells b),
    fun e => h.2 e (mem_segment e)⟩

/-- Signed crossing on the actual decoded source segments. -/
def signed (rank : Cell 14 → Nat) (e f : Segment 14) : Int :=
  let a := assignment.segment e
  let b := assignment.segment f
  SignedHinges.signed (rank a.lower) (rank a.upper) (rank b.lower) (rank b.upper)

private def checkBalanced : Bool :=
  (segments 14).all fun e => (segments 14).all fun f =>
    if e ≠ f ∧ (assignment.segment e).side = (assignment.segment f).side then
      decide (signed rank₁ e f + signed rank₂ e f = 0)
    else true

/-- The displayed arrays really are the full orders specified by the ranks. -/
theorem order_arrays :
    order₁.size = 42 ∧ order₂.size = 42 ∧
    ∀ c, order₁[rank₁ c]? = some (cellId c) ∧
         order₂[rank₂ c]? = some (cellId c) := by
  have h : cells.all (fun c => decide
      (order₁[rank₁ c]? = some (cellId c) ∧ order₂[rank₂ c]? = some (cellId c))) = true := by decide
  exact ⟨by decide, by decide, fun c => of_decide_eq_true (List.all_eq_true.mp h c (mem_cells c))⟩

/-- Two full topological orders with cancelling signed crossings on every
distinct same-page source pair, including pairs involving the padded third row. -/
theorem balanced_pair :
    TopologicalRank rank₁ ∧ TopologicalRank rank₂ ∧
    ∀ e f, e ≠ f → (assignment.segment e).side = (assignment.segment f).side →
      signed rank₁ e f + signed rank₂ e f = 0 := by
  refine ⟨checked_rank rank₁ (by decide), checked_rank rank₂ (by decide), ?_⟩
  have h : checkBalanced = true := by decide
  simp only [checkBalanced, List.all_eq_true] at h
  intro e f different same
  have pair := h e (mem_segment e) f (mem_segment f)
  simpa [different, same] using pair

/-- These ranks give strict total orders on all physical cells. -/
theorem strict_total (rank : Cell 14 → Nat) (h : TopologicalRank rank) :
    (∀ a, ¬ rank a < rank a) ∧
    (∀ a b c, rank a < rank b → rank b < rank c → rank a < rank c) ∧
    (∀ a b, a ≠ b → rank a < rank b ∨ rank b < rank a) := by
  refine ⟨fun a => Nat.lt_irrefl _, fun _ _ _ => Nat.lt_trans, ?_⟩
  intro a b different
  rcases Nat.lt_trichotomy (rank a) (rank b) with less | same | greater
  · exact Or.inl less
  · exact False.elim (different (h.2.1 a b same))
  · exact Or.inr greater

def tripleOrder1 : Array Nat := #[1,40,26,12,3,13,6,34,20,27,41,17,31,15,29,28,14,30,16,21,35,7,32,18,38,24,23,37,9,10,11,8,36,22,19,33,5,4,25,39,2,0]
private def tripleRanks1 : Array Nat := #[41,0,40,4,37,36,6,21,31,28,29,30,3,5,16,13,18,11,23,34,8,19,33,26,25,38,2,9,15,14,17,12,22,35,7,20,32,27,24,39,1,10]
def tripleRank1 (c : Cell 14) : Nat := tripleRanks1[cellId c]!

def tripleOrder2 : Array Nat := #[40,26,38,24,23,37,9,3,6,34,20,21,35,7,10,17,31,1,15,29,28,14,0,12,13,30,16,11,2,8,36,22,32,18,25,39,19,33,5,4,27,41]
private def tripleRanks2 : Array Nat := #[22,17,28,7,39,38,8,13,29,6,14,27,23,24,21,18,26,15,33,36,10,11,31,4,3,34,1,40,20,19,25,16,32,37,9,12,30,5,2,35,0,41]
def tripleRank2 (c : Cell 14) : Nat := tripleRanks2[cellId c]!

def tripleOrder3 : Array Nat := #[1,3,6,34,20,40,26,21,35,7,12,38,24,17,31,32,18,23,37,9,8,36,22,19,33,5,4,10,15,29,28,14,11,30,16,25,39,2,13,27,41,0]
private def tripleRanks3 : Array Nat := #[41,0,37,1,26,25,2,9,20,19,27,32,10,38,31,28,34,13,16,23,4,7,22,17,12,35,6,39,30,29,33,14,15,24,3,8,21,18,11,36,5,40]
def tripleRank3 (c : Cell 14) : Nat := tripleRanks3[cellId c]!

/-- Each of the three additional literal ranks is a full topological order. -/
theorem triple_topological :
    TopologicalRank tripleRank1 ∧ TopologicalRank tripleRank2 ∧ TopologicalRank tripleRank3 := by
  exact ⟨checked_rank _ (by decide), checked_rank _ (by decide), checked_rank _ (by decide)⟩

private def checkTriple : Bool :=
  (segments 14).all fun e => (segments 14).all fun f =>
    if e ≠ f ∧ (assignment.segment e).side = (assignment.segment f).side then
      decide (signed tripleRank1 e f + signed tripleRank2 e f + signed tripleRank3 e f = 0)
    else true

theorem balanced_triple :
    ∀ e f, e ≠ f → (assignment.segment e).side = (assignment.segment f).side →
      signed tripleRank1 e f + signed tripleRank2 e f + signed tripleRank3 e f = 0 := by
  have h : checkTriple = true := by decide
  simp only [checkTriple, List.all_eq_true] at h
  intro e f different same
  have pair := h e (mem_segment e) f (mem_segment f)
  simpa [different, same] using pair

/-- Repetitions are allowed; every member is a complete topological order. -/
def BalancedList (orders : List (Cell 14 → Nat)) : Prop :=
  (∀ rank ∈ orders, TopologicalRank rank) ∧
  ∀ e f, e ≠ f → (assignment.segment e).side = (assignment.segment f).side →
    (orders.map (fun rank => signed rank e f)).sum = 0

private theorem pair_list : BalancedList [rank₁,rank₂] := by
  constructor
  · intro rank member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact balanced_pair.1
    · exact balanced_pair.2.1
  · intro e f different same
    simpa using balanced_pair.2.2 e f different same

private theorem triple_list : BalancedList [tripleRank1,tripleRank2,tripleRank3] := by
  constructor
  · intro rank member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact triple_topological.1
    · exact triple_topological.2.1
    · exact triple_topological.2.2
  · intro e f different same
    have h := balanced_triple e f different same
    simpa [Int.add_assoc] using h

private theorem sumAppend (left right : List Int) :
    (left ++ right).sum = left.sum + right.sum := by
  induction left with
  | nil => simp
  | cons a tail ih => simp [ih, Int.add_assoc]

private theorem balanced_append {left right : List (Cell 14 → Nat)}
    (hl : BalancedList left) (hr : BalancedList right) : BalancedList (left ++ right) := by
  constructor
  · intro rank member
    rcases List.mem_append.mp member with member | member
    · exact hl.1 rank member
    · exact hr.1 rank member
  · intro e f different same
    simp only [List.map_append, sumAppend]
    rw [hl.2 e f different same, hr.2 e f different same]
    rfl

/-- Every denominator at least two is realized by equally weighted complete
orders on this same physical input, by appending copies of the pair/triple. -/
theorem balanced_every_size (k : Nat) (hk : 2 ≤ k) :
    ∃ orders : List (Cell 14 → Nat), orders.length = k ∧ BalancedList orders := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases two : k = 2
    · subst k
      exact ⟨[rank₁,rank₂], rfl, pair_list⟩
    by_cases three : k = 3
    · subst k
      exact ⟨[tripleRank1,tripleRank2,tripleRank3], rfl, triple_list⟩
    have small : k-2 < k := by omega
    have bound : 2 ≤ k-2 := by omega
    obtain ⟨orders, length, balanced⟩ := ih (k-2) small bound
    refine ⟨orders ++ [rank₁,rank₂], ?_, balanced_append balanced pair_list⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

#print axioms balanced_pair
#print axioms balanced_triple
#print axioms balanced_every_size
#print axioms order_arrays
end MapFolding.BalancedGapWitness
