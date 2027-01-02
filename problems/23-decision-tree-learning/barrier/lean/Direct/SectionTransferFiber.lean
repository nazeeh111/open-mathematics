import Direct.SectionTransferRates
import Mathlib.Data.Fintype.Pi

/-!
# Simultaneous variation for disjoint components

A point assigns one value to each component. A word consists of a point
and a value on all remaining positions. Select a subfamily of components
and project their exceptions to the positions outside this subfamily.
This finds a fiber containing a full block where every selected transfer
holds throughout the fiber. Invertibility propagates full rank across this
fiber, so every change of a selected multiplier changes the block there.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Transfer

variable {A X V I J : Type}

/-- A dense set meets a fiber disjoint from all the indicated small sets. -/
theorem clean_fiber [Fintype A] [Fintype X] [Fintype V] {R S : ℕ}
    {G : Finset (X × V)} (E : A → Finset (X × V)) (pos : G.Nonempty)
    (dense : Fintype.card (X × V) ≤ R * #G)
    (rare : ∀ a, S * #(E a) ≤ Fintype.card (X × V))
    (margin : R * (Fintype.card A * Fintype.card X) < S) :
    ∃ x v, (x, v) ∈ G ∧ ∀ a y, (y, v) ∉ E a := by
  let Z := univ.biUnion E
  have count : S * #Z ≤ Fintype.card A * Fintype.card (X × V) := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    exact (sum_le_sum (fun a _ => rare a)).trans (by simp)
  by_contra no
  have sub : G ⊆ (univ : Finset X) ×ˢ Z.image Prod.snd := by
    rintro ⟨x, v⟩ hx
    refine mem_product.mpr ⟨mem_univ _, ?_⟩
    by_contra outside
    refine no ⟨x, v, hx, ?_⟩
    intro a y hy
    exact outside (mem_image.mpr ⟨(y, v), mem_biUnion.mpr ⟨a, mem_univ _, hy⟩, rfl⟩)
  have cover := card_le_card sub
  rw [card_product, card_univ] at cover
  apply not_le_of_gt (Nat.mul_lt_mul_of_pos_right margin (card_pos.mpr pos))
  calc
    _ ≤ S * (Fintype.card X * #Z) :=
      Nat.mul_le_mul_left _ (cover.trans (Nat.mul_le_mul_left _ card_image_le))
    _ ≤ Fintype.card X * (Fintype.card A * (R * #G)) := by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (count.trans (Nat.mul_le_mul_left _ dense))
    _ = _ := by ac_rfl

variable {C : A → Type}

/-- Each component may have a different number of assignments. -/
abbrev Point (C : A → Type) := (a : A) → C a

/-- The other components together with all unselected positions. -/
abbrev Rest (C : A → Type) (V : Type) (a : A) :=
  ((b : { b : A // b ≠ a }) → C b.val) × V

def outside (a : A) (x : Point C) (v : V) : Rest C V a :=
  (fun b => x b.val, v)

variable [DecidableEq A]

def separate (C : A → Type) (V : Type) (a : A) : Point C × V ≃ C a × Rest C V a :=
  ((Equiv.piSplitAt a C).prodCongr (Equiv.refl V)).trans (Equiv.prodAssoc _ _ _)

def block (B : Point C × V → Matrix I J ℚ) (a : A) (c : C a) (u : Rest C V a) :=
  B ((separate C V a).symm (c, u))

theorem block_at (B : Point C × V → Matrix I J ℚ) (a : A) (x : Point C) (v : V) :
    block B a (x a) (outside a x v) = B (x, v) :=
  congrArg B ((separate C V a).symm_apply_apply (x, v))

variable [Fintype A] [∀ a, Fintype (C a)] [Fintype V]

private theorem lift_rare {S : ℕ} {a : A} {E : Finset (Rest C V a)}
    (rare : S * #E ≤ Fintype.card (Rest C V a)) :
    S * #(univ.filter (fun p : Point C × V => outside a p.1 p.2 ∈ E)) ≤
      Fintype.card (Point C × V) := by
  have le : #(univ.filter (fun p : Point C × V => outside a p.1 p.2 ∈ E)) ≤
      #((univ : Finset (C a)) ×ˢ E) := by
    apply card_le_card_of_injOn (separate C V a) _ (separate C V a).injective.injOn
    exact fun _ hp => mem_product.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  rw [card_product, card_univ] at le
  rw [Fintype.card_congr (separate C V a), Fintype.card_prod]
  exact (Nat.mul_le_mul_left _ le).trans (by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ rare)

variable [Fintype I] {B : Point C × V → Matrix I J ℚ}

def fullWords (B : Point C × V → Matrix I J ℚ) : Finset (Point C × V) :=
  univ.filter fun p => rowRank (B p) = Fintype.card I

theorem block_count (B : Point C × V → Matrix I J ℚ) (a : A) :
    #(fullCells (block B a)) = #(fullWords B) := by
  apply le_antisymm
  · apply card_le_card_of_injOn (separate C V a).symm _ (separate C V a).symm.injective.injOn
    exact fun _ hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  apply card_le_card_of_injOn (separate C V a) _ (separate C V a).injective.injOn
  rintro ⟨x, v⟩ hp
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change rowRank (block B a (x a) (outside a x v)) = Fintype.card I
  rw [block_at]
  exact (mem_filter.mp hp).2

theorem block_dense {R : ℕ} (dense : Fintype.card (Point C × V) ≤ R * #(fullWords B))
    (a : A) : Fintype.card (C a × Rest C V a) ≤ R * #(fullCells (block B a)) := by
  rw [← Fintype.card_congr (separate C V a), block_count]
  exact dense

/-- A marginal of the global event is exactly the corresponding slice. -/
theorem fullFiber_count (B : Point C × V → Matrix I J ℚ) (a : A) (c : C a) :
    #((fullWords B).filter (fun p => p.1 a = c)) = #(fullFiber (block B a) c) := by
  let e := separate C V a
  apply card_bij (fun p _ => (e p).2)
  · intro p hp
    obtain ⟨hg, he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change rowRank (B (e.symm (c, (e p).2))) = Fintype.card I
    have first : (e p).1 = c := he
    rw [← first, Prod.mk.eta, Equiv.symm_apply_apply]
    exact (mem_filter.mp hg).2
  · intro p hp q hq eq
    exact e.injective (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq)
  · intro u hu
    refine ⟨e.symm (c, u), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    · exact congrArg Prod.fst (e.apply_symm_apply (c, u))
    · exact congrArg Prod.snd (e.apply_symm_apply (c, u))

/-- Only the product of the assignment counts on the selected subfamily
enters the budget, even if the whole family is much larger. -/
theorem clean_selection (s : Finset A) {G : Finset (Point C × V)} {R S : ℕ}
    (E : A → Finset (Point C × V)) (pos : G.Nonempty)
    (dense : Fintype.card (Point C × V) ≤ R * #G)
    (rare : ∀ a ∈ s, S * #(E a) ≤ Fintype.card (Point C × V))
    (margin : R * (#s * ∏ a ∈ s, Fintype.card (C a)) < S) :
    ∃ x v, (x, v) ∈ G ∧ ∀ a ∈ s, ∀ y : Point C,
      (∀ d ∉ s, y d = x d) → (y, v) ∉ E a := by
  let P := (a : s) → C a.val
  let Q := (a : {d // d ∉ s}) → C a.val
  let e : Point C × V ≃ P × (Q × V) :=
    ((Equiv.piEquivPiSubtypeProd (fun d => d ∈ s) C).prodCongr (Equiv.refl V)).trans
      (Equiv.prodAssoc _ _ _)
  have card : Fintype.card P = ∏ a ∈ s, Fintype.card (C a) :=
    (Fintype.card_pi (α := fun a : s => C a.val)).trans
      (prod_coe_sort s (fun a => Fintype.card (C a)))
  let Z (a : s) := (E a.val).map e.toEmbedding
  have pos' : (G.map e.toEmbedding).Nonempty := by
    rw [← card_pos, card_map]
    exact card_pos.mpr pos
  have dense' : Fintype.card (P × (Q × V)) ≤ R * #(G.map e.toEmbedding) := by
    rw [card_map, ← Fintype.card_congr e]
    exact dense
  have rare' (a : s) : S * #(Z a) ≤ Fintype.card (P × (Q × V)) := by
    rw [show Z a = (E a.val).map e.toEmbedding from rfl, card_map, ← Fintype.card_congr e]
    exact rare a.val a.property
  have small : R * (Fintype.card s * Fintype.card P) < S := by
    rw [Fintype.card_coe, card]
    exact margin
  obtain ⟨x, v, hx, clean⟩ := clean_fiber Z pos' dense' rare' small
  obtain ⟨⟨x₀, v₀⟩, start, he⟩ := mem_map.mp hx
  refine ⟨x₀, v₀, start, ?_⟩
  intro a ha y fixed hy
  have rest : (e (y, v₀)).2 = (e (x₀, v₀)).2 :=
    Prod.ext (funext fun d => fixed d.val d.property) rfl
  apply clean ⟨a, ha⟩ (e (y, v₀)).1
  have last : (e (x₀, v₀)).2 = v := congrArg Prod.snd he
  exact mem_map.mpr ⟨(y, v₀), hy, Prod.ext rfl (rest.trans last)⟩

variable [Fintype J] [DecidableEq I] [Nonempty V]

/-- Freeze unselected components at one assignment. Every change between
distinct multipliers on the selected components changes the block, even
after any simultaneous changes to the other selected components. -/
theorem simultaneous (s : Finset A) {R S : ℕ} {base : Point C} {u : ∀ a, Rest C V a}
    {D : ∀ a, C a → Matrix I I ℚ}
    (dense : Fintype.card (Point C × V) ≤ R * #(fullWords B))
    (laws : ∀ a, Common (block B a) (base a) (u a) (D a))
    (rare : ∀ a, S * #(bad (block B a) (u a)) ≤ Fintype.card (Rest C V a))
    (units : ∀ a ∈ s, ∀ c, IsUnit (D a c))
    (margin : R * (#s * ∏ a ∈ s, Fintype.card (C a)) < S) :
    ∃ (x₀ : Point C) (v : V),
      (∀ x : Point C, (∀ d ∉ s, x d = x₀ d) → rowRank (B (x, v)) = Fintype.card I) ∧
      ∀ a ∈ s, ∀ x y : Point C, (∀ d ∉ s, x d = x₀ d) → (∀ d, d ≠ a → x d = y d) →
        D a (x a) ≠ D a (y a) → B (x, v) ≠ B (y, v) := by
  letI : Nonempty (Point C) := ⟨base⟩
  have pos : (fullWords B).Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le dense))
  let E (a : A) := univ.filter fun p : Point C × V => outside a p.1 p.2 ∈ bad (block B a) (u a)
  obtain ⟨x₀, v, start, clean⟩ :=
    clean_selection s E pos dense (fun a _ => lift_rare (rare a)) margin
  have initial : rowRank (B (x₀, v)) = Fintype.card I := (mem_filter.mp start).2
  have step (a : A) (ha : a ∈ s) (x y : Point C) (fixed : ∀ d ∉ s, x d = x₀ d)
      (same : ∀ d, d ≠ a → x d = y d) (full : rowRank (B (x, v)) = Fintype.card I) :
      rowRank (B (y, v)) = Fintype.card I ∧
        (D a (x a) ≠ D a (y a) → B (x, v) ≠ B (y, v)) := by
    have good : outside a x v ∉ bad (block B a) (u a) :=
      fun h => clean a ha x fixed (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hx := block_at B a x v
    have hy : block B a (y a) (outside a x v) = B (y, v) := by
      have rest : outside a x v = outside a y v :=
        Prod.ext (funext fun d => same d.val d.property) rfl
      rw [rest, block_at]
    have pass := ((laws a).test _).mpr (((laws a).good_iff _).mp good)
    obtain ⟨ranks, eq⟩ := (laws a).propagate pass ⟨x a, by rw [hx, full]⟩
    rw [← hx, ← hy]
    exact ⟨(ranks _).mpr (units a ha _), fun ne e => ne ((eq _ _).mp e)⟩
  have spread (x : Point C) (fixed : ∀ d ∉ s, x d = x₀ d) :
      rowRank (B (x, v)) = Fintype.card I := by
    let fill (t : Finset A) : Point C := fun a => if a ∈ t then x a else x₀ a
    have all (t : Finset A) (sub : t ⊆ s) : rowRank (B (fill t, v)) = Fintype.card I := by
      induction t using Finset.induction_on with
      | empty => simpa [fill] using initial
      | @insert a t _ ih =>
        obtain ⟨ha, ht⟩ := insert_subset_iff.mp sub
        have same (d) (hd : d ∉ s) : fill t d = x₀ d :=
          if_neg fun h => hd (ht h)
        exact (step a ha (fill t) (fill (insert a t)) same
          (fun d hd => by simp [fill, hd]) (ih ht)).1
    have fill_eq : fill s = x := by
      funext d
      by_cases hd : d ∈ s
      · exact if_pos hd
      · exact (if_neg hd).trans (fixed d hd).symm
    rw [← fill_eq]
    exact all s (Subset.refl s)
  exact ⟨x₀, v, spread, fun a ha x y fixed same =>
    (step a ha x y fixed same (spread x fixed)).2⟩

end Direct.Section.Transfer
