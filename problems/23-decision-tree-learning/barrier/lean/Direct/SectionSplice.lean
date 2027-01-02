import Barrier.Cube

/-!
# Splicing a Boolean event across coordinate blocks

A product cut is closed under replacing the coordinates on one side with
those from any other satisfying word. A masked test asks for a failure of
that closure, requiring the two words to agree off the block and mask.
A transition from no to yes locates a bit in every product side containing
the block. The search in `SectionSpliceSearch` uses this fact to discover
the finest product partition.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

abbrev Event (I : Type) := Input I → Bool
abbrev Query (I : Type) := Finset I → Finset I → Bool

variable {I : Type} [DecidableEq I] {E : Event I} {C D M N : Finset I} {i j : I}

def splice (C : Finset I) (x y : Input I) : Input I :=
  fun i => if i ∈ C then x i else y i

def Good (E : Event I) (C : Finset I) : Prop :=
  ∀ x y, E x = true → E y = true → E (splice C x y) = true

def Projects (E : Event I) (C : Finset I) (x : Input I) : Prop :=
  ∃ y, E y = true ∧ Agrees C y x

def Failure (E : Event I) (C M : Finset I) : Prop :=
  ∃ x y, E x = true ∧ E y = true ∧ E (splice C x y) = false ∧
    ∀ i, i ∉ C → i ∉ M → x i = y i

def Exact (E : Event I) (q : Query I) : Prop :=
  ∀ C M, q C M = true ↔ Failure E C M

theorem Failure.mono (f : Failure E C M) (sub : M ⊆ N) : Failure E C N := by
  obtain ⟨x, y, hx, hy, bad, eq⟩ := f
  exact ⟨x, y, hx, hy, bad, fun i hi hn => eq i hi (fun hm => hn (sub hm))⟩

theorem no_empty (E : Event I) (C : Finset I) : ¬ Failure E C ∅ := by
  rintro ⟨x, y, hx, _, bad, eq⟩
  have h : splice C x y = x := by
    funext i
    by_cases hi : i ∈ C
    · simp [splice, hi]
    · simp [splice, hi, eq i hi (by simp)]
  simp [h, hx] at bad

/-- Taking the exterior from the second word erases all differences
outside the product side while leaving the forbidden splice unchanged. -/
theorem Failure.trim (f : Failure E C M) (good : Good E D) (sub : C ⊆ D) :
    Failure E C (M ∩ D) := by
  obtain ⟨x, y, hx, hy, bad, eq⟩ := f
  refine ⟨splice D x y, y, good _ _ hx hy, hy, ?_, ?_⟩
  · have same : splice C (splice D x y) y = splice C x y := by
      funext i
      by_cases hi : i ∈ C
      · simp [splice, hi, sub hi]
      · simp [splice, hi]
    rwa [same]
  intro i hi out
  by_cases hd : i ∈ D
  · have hm : i ∉ M := fun h => out (mem_inter.mpr ⟨h, hd⟩)
    simp [splice, hd, eq i hi hm]
  · simp [splice, hd]

theorem mask_iff (good : Good E D) (sub : C ⊆ D) :
    Failure E C M ↔ Failure E C (M ∩ D) :=
  ⟨fun f => f.trim good sub, fun f => f.mono inter_subset_left⟩

/-- An added bit which changes the answer must be new and must belong
to every product side containing the current block. -/
theorem transition (no : ¬ Failure E C M) (yes : Failure E C (insert j M)) :
    j ∉ C ∧ j ∉ M ∧ ∀ D, Good E D → C ⊆ D → j ∈ D := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨x, y, hx, hy, bad, eq⟩ := yes
    refine no ⟨x, y, hx, hy, bad, fun i hi hm => eq i hi ?_⟩
    exact fun mem => (mem_insert.mp mem).elim (fun e => hi (e.symm ▸ h)) hm
  · intro h
    exact no (yes.mono (insert_subset_iff.mpr ⟨h, Subset.refl _⟩))
  intro D good sub
  by_contra out
  apply no
  apply (yes.trim good sub).mono
  intro i hi
  obtain ⟨hin, hd⟩ := mem_inter.mp hi
  exact (mem_insert.mp hin).elim (fun e => (out (e ▸ hd)).elim) id

variable [Fintype I]

theorem no_full_iff : ¬ Failure E C univ ↔ Good E C := by
  constructor
  · intro h x y hx hy
    exact Bool.eq_true_of_not_eq_false fun bad =>
      h ⟨x, y, hx, hy, bad, fun i _ hi => (hi (mem_univ _)).elim⟩
  · rintro good ⟨x, y, hx, hy, bad, _⟩
    simp [good _ _ hx hy] at bad

theorem good_iff_product : Good E C ↔ ∀ x,
    E x = true ↔ Projects E C x ∧ Projects E (univ \ C) x := by
  constructor
  · intro good x
    constructor
    · intro hx
      exact ⟨⟨x, hx, fun _ _ => rfl⟩, ⟨x, hx, fun _ _ => rfl⟩⟩
    rintro ⟨⟨y, hy, ey⟩, ⟨z, hz, ez⟩⟩
    have e : splice C y z = x := by
      funext i
      by_cases hi : i ∈ C
      · simp [splice, hi, ey i hi]
      · simp [splice, hi, ez i (mem_sdiff.mpr ⟨mem_univ _, hi⟩)]
    exact e ▸ good _ _ hy hz
  · intro product x y hx hy
    apply (product _).mpr
    exact ⟨⟨x, hx, fun i hi => by simp [splice, hi]⟩,
      ⟨y, hy, fun i hi => by simp [splice, (mem_sdiff.mp hi).2]⟩⟩

/-- The exhaustive implementation can be replaced by any exact masked query. -/
def exhaustive (E : Event I) : Query I := fun C M =>
  decide (∃ x y, E x = true ∧ E y = true ∧ E (splice C x y) = false ∧
    ∀ i, i ∉ C → i ∉ M → x i = y i)

theorem exhaustive_exact (E : Event I) : Exact E (exhaustive E) := by
  intro C M
  simp only [exhaustive, decide_eq_true_eq, Failure]

/-- A partition is represented by the block containing each coordinate.
The refinement condition is maintained for every product cut at once. -/
structure Compatible (E : Event I) (P : I → Finset I) : Prop where
  self : ∀ i, i ∈ P i
  coherent : ∀ i j, j ∈ P i → P j = P i
  refines : ∀ D, Good E D → ∀ i ∈ D, P i ⊆ D

structure Factors (E : Event I) (P : I → Finset I) : Prop extends Compatible E P where
  good : ∀ i, Good E (P i)

variable {P Q : I → Finset I}

def blocks (P : I → Finset I) : Finset (Finset I) := univ.image P

theorem mem_blocks (P : I → Finset I) (i : I) : P i ∈ blocks P :=
  mem_image.mpr ⟨i, mem_univ _, rfl⟩

instance decProjects (E : Event I) (C : Finset I) (x : Input I) :
    Decidable (Projects E C x) := by
  unfold Projects Agrees
  infer_instance

/-- Full-cube factors are omitted. -/
def retained (E : Event I) (P : I → Finset I) : Finset (Finset I) :=
  (blocks P).filter fun C => ∃ x, ¬ Projects E C x

theorem mem_retained :
    C ∈ retained E P ↔ C ∈ blocks P ∧ ∃ x, ¬ Projects E C x :=
  mem_filter

theorem Factors.disjoint (h : Factors E P) :
    Set.PairwiseDisjoint (↑(retained E P) : Set (Finset I)) id := by
  intro C hc D hd ne
  obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_retained.mp hc).1
  obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_retained.mp hd).1
  exact disjoint_left.mpr fun k hi hj =>
    ne ((h.coherent i k hi).symm.trans (h.coherent j k hj))

omit [Fintype I] in
theorem Factors.unique (h : Factors E P) (g : Factors E Q) : P = Q := by
  funext i
  exact Subset.antisymm (h.refines _ (g.good i) i (g.self i))
    (g.refines _ (h.good i) i (h.self i))

/-- Successive splices assemble any consistent family of projected words. -/
theorem Factors.product (h : Factors E P) (nonempty : ∃ w, E w = true) (x : Input I) :
    E x = true ↔ ∀ C ∈ blocks P, Projects E C x := by
  refine ⟨fun hx _ _ => ⟨x, hx, fun _ _ => rfl⟩, ?_⟩
  intro proj
  have paste (S : Finset (Finset I)) (sub : S ⊆ blocks P) :
      ∃ y, E y = true ∧ ∀ C ∈ S, Agrees C y x := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨w, hw⟩ := nonempty
      exact ⟨w, hw, by simp⟩
    | @insert C S _ ih =>
      obtain ⟨hc, ss⟩ := insert_subset_iff.mp sub
      obtain ⟨y, hy, ey⟩ := ih ss
      obtain ⟨z, hz, ez⟩ := proj _ hc
      have good : Good E C := by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hc
        exact h.good i
      refine ⟨splice C z y, good _ _ hz hy, ?_⟩
      intro D hd j hj
      by_cases hjc : j ∈ C
      · simp [splice, hjc, ez j hjc]
      · have hds : D ∈ S := (mem_insert.mp hd).resolve_left (fun e => hjc (e ▸ hj))
        simp [splice, hjc, ey D hds j hj]
  obtain ⟨y, hy, eq⟩ := paste (blocks P) (Subset.refl _)
  have e : y = x := funext fun i => eq _ (mem_blocks P i) i (h.self i)
  exact e ▸ hy

end Direct.Section.Splice
