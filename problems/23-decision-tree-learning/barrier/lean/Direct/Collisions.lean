import Direct.Graphs

/-! Signed events with short supports and disjoint simultaneous
markers. The tie convention may be any total function on the cube.
Only the value on inputs carrying a single activation matters. -/

open Finset UniformBarrier
open scoped BigOperators Classical
noncomputable section
namespace Direct.Graphs

variable {I R J Q : Type} [DecidableEq I] [DecidableEq R]

structure Events (I R J : Type) where
  members : J → Finset R
  pay : I → Finset R
  need : J × Bool → Finset I
  word : J × Bool → Input I
  marker : J × Bool → Finset I

namespace Events

variable (E : Events I R J)

def on (i : J × Bool) (x : Input I) := Agrees (E.need i) x (E.word i)
def multiple (x : Input I) := ∃ i j, i ≠ j ∧ E.on i x ∧ E.on j x

def response (tie : Input I → Bool) (x : Input I) : Bool :=
  if h : ∃! i, E.on i x then (Classical.choose h).2 else tie x

def charge (S : Finset I) := S.biUnion E.pay
def missed (S : Finset I) := ∃ j : J, ∀ r ∈ E.charge S, r ∉ E.members j

def loss (tie : Input I → Bool) (q : Input I → Q) (predict : Q → Bool) (x : Input I) :=
  predict (q x) ≠ E.response tie x

omit [DecidableEq I] [DecidableEq R] in
theorem singleton (tie : Input I → Bool) {x : Input I} {i : J × Bool}
    (hit : E.on i x) (one : ¬ E.multiple x) : E.response tie x = i.2 := by
  have h : ∃! j, E.on j x :=
    ⟨i,hit,fun j hj => by_contra fun ne => one ⟨j,i,ne,hj,hit⟩⟩
  have eq := h.unique (Classical.choose_spec h).1 hit
  simp only [response,dif_pos h,eq]

omit [DecidableEq I] in
theorem small_charge {a : ℕ} (cap : ∀ i, (E.pay i).card ≤ a) (S : Finset I) :
    (E.charge S).card ≤ S.card*a := by
  apply card_biUnion_le.trans
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
    (sum_le_sum (s := S) (fun i _ => cap i))

/-- Width and separation can be inspected from the event patterns
and the row incidence relation, before any partition is supplied. -/
structure Layout (U G : ℕ) : Prop where
  width : ∀ i, (E.need i).card ≤ U
  hitsRow : ∀ i, ∀ k ∈ E.need i, ∃ r ∈ E.pay k, r ∈ E.members i.1
  size : ∀ i, G ≤ (E.marker i).card
  subset : ∀ i, E.marker i ⊆ E.need i
  separate : ∀ i j, i ≠ j → ∀ x, E.on i x → E.on j x → Disjoint (E.marker i) (E.marker j)

variable [Fintype I] [Fintype J] {U G b W : ℕ}

theorem collision_budget (few : 32*Fintype.card J ≤ 2^b)
    (markers : G = W+2*b) (width : U = W+G) :
    (256*2^U) * Fintype.card ((J × Bool) × (J × Bool)) * 1 ≤ (2:ℕ)^(G+G) := by
  have cap := Nat.pow_le_pow_left few 2
  rw [← pow_mul] at cap
  rw [mul_one,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  have grow := Nat.mul_le_mul_left (2^U) cap
  rw [← pow_add, show U+b*2 = G+G by omega] at grow
  linarith only [grow]

omit [DecidableEq R] in
theorem collisions (layout : E.Layout U G) (few : 32*Fintype.card J ≤ 2^b)
    (markers : G = W+2*b) (width : U = W+G) :
    (256*2^U) * (univ.filter E.multiple).card ≤ Fintype.card (Input I) := by
  let C := fun ij : (J × Bool) × (J × Bool) => univ.filter fun x =>
    ij.1 ≠ ij.2 ∧ E.on ij.1 x ∧ E.on ij.2 x
  refine Count.union_bound _ C ?_ (Nat.pow_pos (by decide)) (collision_budget few markers width) ?_
  · intro x hx
    obtain ⟨i,j,ok⟩ := (mem_filter.mp hx).2
    exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ok⟩⟩
  rintro ⟨i,j⟩
  rw [one_mul,mul_comm]
  by_cases empty : C (i,j) = ∅
  · simp [empty]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨ne,hi,hj⟩ := (mem_filter.mp hx).2
  have sep := layout.separate i j ne x hi hj
  have size : G+G ≤ (E.marker i ∪ E.marker j).card := by
    rw [card_union_of_disjoint sep]
    exact Nat.add_le_add (layout.size i) (layout.size j)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) size)).trans
  apply pinned_bound _ _ x
  intro y hy k hk
  obtain ⟨_,yi,yj⟩ := (mem_filter.mp hy).2
  rcases mem_union.mp hk with a|a
  · exact (yi _ (layout.subset i a)).trans (hi _ (layout.subset i a)).symm
  exact (yj _ (layout.subset j a)).trans (hj _ (layout.subset j a)).symm

variable [Fintype Q] (q : Input I → Q) (fixed : Q → Finset I)
    (predict : Q → Bool) (tie : Input I → Bool)

omit [Fintype J] in
theorem local_to_global (layout : E.Layout U G)
    (gr : ∀ i, Graph (part q i) (fixed i)) :
    (univ.filter fun x => E.missed (fixed (q x))).card ≤
      ((univ.filter (E.loss tie q predict)).card + (univ.filter E.multiple).card) * 2^U := by
  apply aggregate_error q fixed gr _ _ (fun i => E.missed (fixed i))
  intro i hi
  obtain ⟨j,miss⟩ := hi
  let e := (j,!(predict i))
  refine ⟨E.need e,layout.width e,?_,E.word e,?_⟩
  · intro k hk hk'
    obtain ⟨r,hr,mem⟩ := layout.hitsRow e k hk
    exact miss r (mem_biUnion.mpr ⟨k,hk',hr⟩) mem
  intro x hx hit
  by_cases many : E.multiple x
  · exact .inr many
  left
  have name : q x = i := (mem_filter.mp hx).2
  unfold loss
  rw [name,E.singleton tie (i := e) hit many]
  simp [e]

/-- Scan the listed sets of determined coordinates. At least one
shallow set yields a cover. Neither the predictions nor the functions
of the free coordinates are needed to perform this scan. -/
theorem finds_cover {D a : ℕ} (layout : E.Layout U G)
    (few : 32*Fintype.card J ≤ 2^b) (markers : G = W+2*b) (width : U = W+G)
    (cap : ∀ i, (E.pay i).card ≤ a) (gr : ∀ i, Graph (part q i) (fixed i))
    (parts : 8 * Fintype.card Q ≤ 2^(D+1))
    (err : 4 * (univ.filter (E.loss tie q predict)).card * 2^U ≤ Fintype.card (Input I)) :
    ∃ i, (fixed i).card ≤ D ∧ (E.charge (fixed i)).card ≤ D*a ∧
      ∀ j, ∃ r ∈ E.charge (fixed i), r ∈ E.members j := by
  have hard := E.local_to_global q fixed predict tie layout gr
  have rare := E.collisions layout few markers width
  have deep := deep_mass q fixed gr D
  let Z := univ.filter fun x => E.missed (fixed (q x))
  let H := univ.filter fun x => D < (fixed (q x)).card
  have tiny : 8*H.card ≤ Fintype.card (Input I) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := D+1) (by decide : 0 < 2))
    unfold H
    linarith only [deep,Nat.mul_le_mul_right (Fintype.card (Input I)) parts]
  have clean : ∃ x, x ∉ H ∧ x ∉ Z := by
    by_contra! no
    have all : univ ⊆ H ∪ Z := by
      intro x _
      by_cases h : x ∈ H
      · exact mem_union_left _ h
      exact mem_union_right _ (no x h)
    have union := (card_le_card all).trans (card_union_le _ _)
    rw [card_univ] at union
    unfold Z at union
    linarith only [union,tiny,hard,err,rare,Fintype.card_pos (α := Input I)]
  obtain ⟨x,hx,hz⟩ := clean
  have shallow : (fixed (q x)).card ≤ D := le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨q x,shallow,(E.small_charge cap _).trans (Nat.mul_le_mul_right _ shallow),?_⟩
  intro j
  by_contra! missed
  exact hz (mem_filter.mpr ⟨mem_univ _,j,missed⟩)

end Events
end Direct.Graphs
