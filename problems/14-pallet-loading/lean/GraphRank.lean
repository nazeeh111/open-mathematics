import RunRanks

/-! Count exactly the candidates computed from the retained opposite runs. -/
namespace PalletLoading.ForcedCrossing
open Finset

variable {r : Run} {mark : Box → Prop} {U : Type} [Fintype U] [DecidableEq U]
variable {q : U → Run} {f : ℕ → U}

def neighbors (r : Run) (q : U → Run) : Finset U :=
  univ.filter fun u => Candidate r (q u)

def position (r : Run) (q : U → Run) (u : U) : ℕ :=
  ((neighbors r q).filter fun v => earlier r.up (q v).body (q u).body).card

/-- The geometric inputs for one row against an entire family of column
runs. The function f chooses a column run actually containing the box in
each internal row slot. It is used in the proof, not by the decoder. -/
structure Family (r : Run) (q : U → Run) (f : ℕ → U) (mark : Box → Prop) : Prop where
  row : Valid r true mark
  col : ∀ u, Valid (q u) false mark
  parent : ∀ u, (r.facing true).meets (q u).body → ((q u).facing false).meets r.body →
    Compatible r (q u) ∧ AtMostOne r (q u)
  blocked : ∀ u, Blocked r (q u)
  found : ∀ i, r.inner i → ∃ j, Shared r (q (f i)) i j
  separate : ∀ u v, Candidate r (q u) → Candidate r (q v) → u ≠ v →
    (q u).body.hi ≤ (q v).body.lo ∨ (q v).body.hi ≤ (q u).body.lo

omit [Fintype U] [DecidableEq U] in
theorem Family.hit (h : Family r q f mark) {i : ℕ} (hi : r.inner i) :
    Candidate r (q (f i)) ∧ (r.across true i).within (q (f i)).body := by
  obtain ⟨j,p⟩ := h.found i hi
  exact ⟨shared_candidate h.row (h.col _) (h.blocked _) p,
    (row_contains h.row (h.col _) p).1⟩

omit [Fintype U] [DecidableEq U] in
theorem Family.injective (h : Family r q f mark) :
    Set.InjOn f ↑(Ico 1 r.last) := by
  intro i hi j hj eq
  have ri : r.inner i := mem_Ico.mp hi
  have rj : r.inner j := mem_Ico.mp hj
  obtain ⟨u,a⟩ := h.found i ri
  obtain ⟨v,b⟩ := h.found j rj
  rw [eq] at a
  exact (shared_unique h.row (h.col _) (h.blocked _) a b).1

omit [Fintype U] [DecidableEq U] in
theorem Family.partners (h : Family r q f mark) :
    Partners r true (fun i => (q (f i)).body) := by
  refine ⟨fun _ hi => (h.hit hi).2,?_⟩
  intro i j hi hj ne
  exact h.separate _ _ (h.hit hi).1 (h.hit hj).1
    (fun eq => ne (h.injective (mem_Ico.mpr hi) (mem_Ico.mpr hj) eq))

theorem Family.image_eq (h : Family r q f mark) :
    neighbors r q = (Ico 1 r.last).image f := by
  ext u
  simp only [neighbors,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · intro test
    obtain ⟨⟨i,j⟩,a,_⟩ := (local_decoder h.row (h.col u) (h.parent u) (h.blocked u)).mp test
    have hi : r.inner i := a.1
    refine ⟨i,mem_Ico.mpr hi,?_⟩
    apply Classical.byContradiction
    intro ne
    have s := h.separate _ _ (h.hit hi).1 test ne
    have c := (h.hit hi).2
    have e : (r.across true i).within (q u).body := (row_contains h.row (h.col u) a).1
    have g := h.row.good i (Nat.le_of_lt hi.2)
    unfold Span.good at g
    unfold Span.within at c e
    omega
  · rintro ⟨i,hi,rfl⟩
    exact (h.hit (mem_Ico.mp hi)).1

theorem Family.degree (h : Family r q f mark) :
    (neighbors r q).card = r.last-1 := by
  rw [h.image_eq,card_image_of_injOn h.injective,Nat.card_Ico]

theorem Family.rank_eq (h : Family r q f mark) {i : ℕ} (hi : r.inner i) :
    position r q (f i) = i-1 := by
  rw [position,h.image_eq,filter_image]
  rw [card_image_of_injOn]
  · exact PalletLoading.ForcedCrossing.rank_eq h.row h.partners hi
  · intro a ha b hb eq
    exact h.injective (mem_filter.mp ha).1 (mem_filter.mp hb).1 eq

/-- Degree, zero-based position, and the upper offset used for clipping. -/
theorem recover_from_neighbors (h : Family r q f mark) {w i : ℕ} (slots : UnitSlots r w)
    (hi : r.inner i) :
    r.body.hi - r.body.lo = (neighbors r q).card * w ∧
    r.cut i = r.body.lo + position r q (f i) * w ∧
    position r q (f i) + 1 ≤ Fintype.card U := by
  obtain ⟨x,y⟩ := reconstruct h.row h.partners slots hi
  rw [PalletLoading.ForcedCrossing.rank_eq h.row h.partners hi] at x
  rw [Nat.card_Ico] at y
  have less := (neighbors r q).card_le_univ
  rw [h.degree] at less
  rw [h.degree,h.rank_eq hi]
  unfold Run.inner at hi
  exact ⟨y,x,by omega⟩

#print axioms Family.image_eq
#print axioms Family.degree
#print axioms Family.rank_eq
#print axioms recover_from_neighbors
end PalletLoading.ForcedCrossing
