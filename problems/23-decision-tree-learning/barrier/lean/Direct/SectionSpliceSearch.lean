import Direct.SectionSplice

/-!
# Merging across a failing cut

The executable search starts at the singleton partition. For a block
it scans mask prefixes in the supplied coordinate order and uses the
first positive test. Bits already in the block can stay in the order,
as they never create a transition. Each successful merge costs one
unit of fuel. At most the number of coordinates minus one is needed.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

variable {I : Type} [DecidableEq I] {E : Event I} {q : Query I}
    {P : I → Finset I} {C D M : Finset I} {a b : I}

def Link (E : Event I) (C : Finset I) (j : I) : Prop :=
  j ∉ C ∧ ∀ D, Good E D → C ⊆ D → j ∈ D

def seek (q : Query I) (C : Finset I) : Finset I → List I → Option I
  | _, [] => none
  | M, j :: xs =>
    if q C (insert j M) then some j else seek q C (insert j M) xs

theorem seek_spec (exactQ : Exact E q) (no : ¬ Failure E C M) (xs : List I) :
    match seek q C M xs with
    | none => ¬ Failure E C (M ∪ xs.toFinset)
    | some j => Link E C j := by
  induction xs generalizing M with
  | nil => simpa [seek] using no
  | cons j xs ih =>
    by_cases yes : q C (insert j M) = true
    · simp only [seek, if_pos yes]
      have ht := transition no ((exactQ _ _).mp yes)
      exact ⟨ht.1, ht.2.2⟩
    simp only [seek, if_neg yes, List.toFinset_cons, union_insert, insert_union]
    have h := ih (M := insert j M) (fun f => yes ((exactQ _ _).mpr f))
    simpa only [insert_union] using h

/-- Scan the current blocks by representatives. Re-testing a repeated
representative is harmless. -/
def scan (q : Query I) (order : List I) (P : I → Finset I) : List I → Option (I × I)
  | [] => none
  | i :: xs =>
    match seek q (P i) ∅ order with
    | some j => some (i, j)
    | none => scan q order P xs

variable [Fintype I] {order : List I}

theorem scan_spec (exactQ : Exact E q) (all : order.toFinset = univ)
    (P : I → Finset I) (xs : List I) :
    match scan q order P xs with
    | none => ∀ i ∈ xs, Good E (P i)
    | some ij => Link E (P ij.1) ij.2 := by
  induction xs with
  | nil => simp [scan]
  | cons i xs ih =>
    have h := seek_spec exactQ (no_empty E (P i)) order
    rw [all, empty_union] at h
    cases e : seek q (P i) ∅ order with
    | some j => simpa only [scan, e] using (show Link E (P i) j by simpa [e] using h)
    | none =>
      have good : Good E (P i) := by simpa only [e, no_full_iff] using h
      cases r : scan q order P xs with
      | some ij => simpa only [scan, e, r] using (show Link E (P ij.1) ij.2 by simpa [r] using ih)
      | none =>
        have rest : ∀ k ∈ xs, Good E (P k) := by simpa only [r] using ih
        simpa only [scan, e, r, List.forall_mem_cons] using And.intro good rest

theorem Good.compl (h : Good E D) : Good E (univ \ D) := by
  intro x y hx hy
  have eq : splice (univ \ D) x y = splice D y x := by
    funext i
    by_cases hi : i ∈ D <;> simp [splice, hi]
  rw [eq]
  exact h _ _ hy hx

theorem Compatible.same_side (h : Compatible E P) (link : Link E (P a) b)
    (good : Good E D) : a ∈ D ↔ b ∈ D := by
  constructor
  · exact fun ha => link.2 D good (h.refines D good a ha)
  intro hb
  by_contra out
  have ha : a ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _, out⟩
  exact (mem_sdiff.mp
    (link.2 _ good.compl (h.refines _ good.compl a ha))).2 hb

/-- Replace the blocks of `a` and `b` by their union. -/
def merge (P : I → Finset I) (a b i : I) : Finset I :=
  if P i = P a ∨ P i = P b then P a ∪ P b else P i

theorem Compatible.merged (h : Compatible E P) (link : Link E (P a) b) :
    Compatible E (Splice.merge P a b) := by
  constructor
  · intro i
    unfold Splice.merge
    split
    · next e =>
        have hi := h.self i
        exact mem_union.mpr (e.imp (fun t : P i = P a => t ▸ hi) (fun t : P i = P b => t ▸ hi))
    exact h.self i
  · intro i j hj
    unfold Splice.merge at hj ⊢
    by_cases e : P i = P a ∨ P i = P b
    · rw [if_pos e] at hj ⊢
      rw [if_pos ((mem_union.mp hj).imp (h.coherent a j) (h.coherent b j))]
    rw [if_neg e] at hj
    rw [h.coherent i j hj]
  intro D good i hi
  have sub := h.refines D good i hi
  unfold Splice.merge
  split
  · next e =>
      have side := h.same_side link good
      have ha : a ∈ D := e.elim (fun t => sub (t.symm ▸ h.self a))
        (fun t => side.mpr (sub (t.symm ▸ h.self b)))
      exact union_subset (h.refines D good a ha) (h.refines D good b (side.mp ha))
  exact sub

theorem Compatible.decrease (h : Compatible E P) (link : Link E (P a) b) :
    (blocks (merge P a b)).card < (blocks P).card := by
  have ne : P b ≠ P a := fun e => link.1 (e ▸ h.self b)
  have hb : P b ∈ (blocks P).erase (P a) := mem_erase.mpr ⟨ne, mem_blocks _ _⟩
  have pos := card_pos.mpr (show ((blocks P).erase (P a)).Nonempty from ⟨_, hb⟩)
  have sub : blocks (merge P a b) ⊆
      insert (P a ∪ P b) (((blocks P).erase (P a)).erase (P b)) := by
    intro X hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    unfold merge
    split
    · exact mem_insert_self _ _
    · next e =>
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun t => e (.inr t),
          mem_erase.mpr ⟨fun t => e (.inl t), mem_blocks P i⟩⟩)
  have le := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_erase_of_mem hb, card_erase_of_mem (mem_blocks P a)] at le
  rw [card_erase_of_mem (mem_blocks P a)] at pos
  omega

def search (q : Query I) (order : List I) : ℕ → (I → Finset I) → I → Finset I
  | 0, P => P
  | k+1, P =>
    match scan q order P order with
    | none => P
    | some ij => search q order k (merge P ij.1 ij.2)

theorem search_factors (exactQ : Exact E q) (all : order.toFinset = univ)
    (h : Compatible E P) {k : ℕ} (fuel : (blocks P).card ≤ k + 1) :
    Factors E (search q order k P) := by
  induction k generalizing P with
  | zero =>
    refine ⟨h, fun i => ?_⟩
    have full : P i = univ := by
      apply eq_univ_of_forall
      intro j
      have e := card_le_one_iff.mp fuel (mem_blocks P j) (mem_blocks P i)
      exact e ▸ h.self j
    change Good E (P i)
    rw [full]
    intro x y hx _
    have e : splice univ x y = x := by funext j; simp [splice]
    rwa [e]
  | succ k ih =>
    have spec := scan_spec exactQ all P order
    cases e : scan q order P order with
    | none =>
      have stop : ∀ i ∈ order, Good E (P i) := by simpa only [e] using spec
      rw [search, e]
      exact ⟨h, fun i => stop i (List.mem_toFinset.mp (all.symm ▸ mem_univ i))⟩
    | some ij =>
      have link : Link E (P ij.1) ij.2 := by simpa only [e] using spec
      rw [search, e]
      exact ih (h.merged link) (Nat.le_of_lt_succ ((h.decrease link).trans_le fuel))

def discover (q : Query I) (order : List I) : I → Finset I :=
  search q order (Fintype.card I - 1) (fun i => {i})

theorem discover_factors (exactQ : Exact E q) (all : order.toFinset = univ) :
    Factors E (discover q order) := by
  apply search_factors exactQ all
  · exact ⟨fun _ => mem_singleton_self _, fun i j e => by simp [mem_singleton.mp e],
      fun _ _ _ hi => singleton_subset_iff.mpr hi⟩
  · apply (card_image_le (s := (univ : Finset I))).trans
    rw [card_univ]
    omega

/-- The cut tests alone determine the same partition for every order. -/
theorem independent {r : Query I} {ys : List I}
    (hq : Exact E q) (hr : Exact E r)
    (o : order.toFinset = univ) (p : ys.toFinset = univ) :
    discover q order = discover r ys :=
  (discover_factors hq o).unique (discover_factors hr p)

end Direct.Section.Splice
