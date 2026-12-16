import Direct.Inspect

/-! A batch with zero tolerated rivals. The source is read in full.
Every inspected position in a rival is charged just once. -/

open Finset Direct.Slots UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Windows

variable {m : ℕ}

def rivals (r : Rank m) (i : Side m) (S : Finset (Side m)) : Finset (Pos m) :=
  univ.filter fun p => p.1 ≠ i ∧ ∀ t ∈ S, r p.1 i p.2 ≤ r i p.1 t

theorem prefix_anti {r : Rank m} {i : Side m} {S H : Finset (Side m)}
    (s : H ⊆ S) : rivals r i S ⊆ rivals r i H := by
  intro p hp
  obtain ⟨u,v,g⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨u,v,fun t ht => g t (s ht)⟩

theorem prefix_short {r : Rank m} {i : Side m} {S : Finset (Side m)}
    (short : ∀ a, (watch r a).card ≤ 6*(m+m)) (pos : 0 < m) (size : m ≤ S.card) :
    (rivals r i S).card ≤ 6*(m+m) := by
  obtain ⟨H,sub,sz⟩ := exists_subset_card_eq size
  let a : Term m := ⟨i,H,sz,card_pos.mp (by omega)⟩
  refine le_trans (card_le_card (?_ : rivals r i S ⊆ watch r a)) (short a)
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,Or.inr (mem_filter.mp (prefix_anti sub hp)).2.2⟩

variable [NeZero (m+m)]

def checks (r : Rank m) (x : Input (Pos m)) (i : Side m) := rivals r i (starts x i)
def readout (r : Rank m) (x : Input (Pos m)) (i : Side m) :=
  (checks r x i).biUnion (seen x)

def wins (r : Rank m) (x : Input (Pos m)) (i : Side m) : Prop :=
  m ≤ (starts x i).card ∧ (∀ p ∈ checks r x i, ¬High x p) ∧
    (readout r x i).card ≤ 1000*(m+m)

def success (r : Rank m) (x : Input (Pos m)) := ∃ i, wins r x i
def trace (r : Rank m) (x : Input (Pos m)) (i : Side m) :=
  row i ∪ readout r x i

variable {r : Rank m} {x y : Input (Pos m)} {i j : Side m}

theorem source_high (w : wins r x i) :
    64*(holes x (row i)).card ≤ m+m := by
  have pos : 0 < m := by have : m+m ≠ 0 := NeZero.ne _; omega
  obtain ⟨k,hk⟩ := card_pos.mp (pos.trans_le w.1)
  exact high_few (p := (i,k)) (mem_filter.mp hk).2

theorem unique_winner (a : wins r x i) (b : wins r x j) : i = j := by
  by_contra diff
  have pos : 0 < m := by have : m+m ≠ 0 := NeZero.ne _; omega
  obtain ⟨u,hu,lo⟩ := exists_min_image (starts x i) (r i j) (card_pos.mp (pos.trans_le a.1))
  obtain ⟨v,hv,hi⟩ := exists_min_image (starts x j) (r j i) (card_pos.mp (pos.trans_le b.1))
  rcases le_total (r i j u) (r j i v) with le|le
  · exact b.2.1 (i,u) (mem_filter.mpr
      ⟨mem_univ _,diff,fun t ht => le.trans (hi _ ht)⟩) (mem_filter.mp hu).2
  exact a.2.1 (j,v) (mem_filter.mpr
    ⟨mem_univ _,Ne.symm diff,fun t ht => le.trans (lo _ ht)⟩) (mem_filter.mp hv).2

theorem trace_bound (w : wins r x i) : (trace r x i).card ≤ 1001*(m+m) := by
  refine le_trans (card_union_le _ _) ?_
  rw [size_row]
  have := w.2.2
  omega

theorem same_starts (e : Agrees (row i) y x) : starts y i = starts x i := by
  ext t
  have d : Agrees (seen x (i,t)) y x := fun k hk => e _ (arc_row (i,t) _ hk)
  simp only [starts,mem_filter,(inspect_same d).2]

theorem same_trace (w : wins r x i) (e : Agrees (trace r x i) y x) :
    wins r y i ∧ trace r y i = trace r x i := by
  have own := same_starts (i := i) (x := x) (y := y) (fun _ h => e _ (mem_union_left _ h))
  have seats : checks r y i = checks r x i := by rw [checks,own,checks]
  have localEq : ∀ p ∈ checks r x i, Agrees (seen x p) y x := by
    intro p hp z hz
    exact e _ (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,hz⟩))
  have cost : readout r y i = readout r x i := by
    unfold readout
    rw [seats]
    apply biUnion_congr rfl
    intro p hp
    rw [seen,(inspect_same (localEq p hp)).1,seen]
  constructor
  · unfold wins
    rw [own,seats,cost]
    exact ⟨w.1,fun p hp h => w.2.1 p hp ((inspect_same (localEq p hp)).2.mp h),w.2.2⟩
  rw [trace,cost,trace]

/-- The assertion about rival reads quantifies over hypothetical sets
as well, so that later changes of the source cannot break it. -/
def blocked (r : Rank m) (x : Input (Pos m)) (i : Side m) :=
  (∃ j, j ≠ i ∧ 64*(holes x (row j)).card ≤ m+m) ∨
  ∃ S : Finset (Side m), m ≤ S.card ∧
    1000*(m+m) < ((rivals r i S).biUnion (seen x)).card

theorem elect (clear : ¬blocked r x i) (few : 1024*(holes x (row i)).card < m+m) :
    wins r x i := by
  have size := (robust few).le
  refine ⟨size,?_,le_of_not_gt (fun h => clear (.inr ⟨_,size,h⟩))⟩
  intro p hp high
  exact clear (.inl ⟨p.1,(mem_filter.mp hp).2.1,high_few high⟩)

theorem unblocked (clear : ¬blocked r x i) (outside : ∀ p : Pos m, p.1 ≠ i → y p = x p) :
    ¬blocked r y i := by
  apply mt _ clear
  rintro (⟨j,ne,u⟩|⟨S,big,h⟩)
  · have agree : Agrees (row j) y x := fun p hp => outside _ ((in_row.mp hp).symm ▸ ne)
    rw [holes_agree agree] at u
    exact Or.inl ⟨j,ne,u⟩
  right
  refine ⟨S,big,?_⟩
  have stable : (rivals r i S).biUnion (seen y) = (rivals r i S).biUnion (seen x) := by
    apply biUnion_congr rfl
    intro p hp
    have agree : Agrees (seen x p) y x := by
      intro z hz
      apply outside
      rw [in_row.mp (arc_row p _ hz)]
      exact (mem_filter.mp hp).2.1
    rw [seen,(inspect_same agree).1,seen]
  rwa [stable] at h

end Direct.Windows
