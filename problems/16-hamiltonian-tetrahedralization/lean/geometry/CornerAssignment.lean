import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Two distinctly labelled corners per site

T indexes the triangles left after reserving the two triangles on one
specified side of the outer face. V omits the three outer sites.
For each site, a slot is available for each label in a common finite palette.
The same label may occur at many triangles. No cyclic order is assumed in
the matching argument.
-/
noncomputable section
open Finset
open scoped Classical
namespace CornerAssignment

variable {T V E C : Type}

private theorem count_if (s : Finset T) (P : T → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ a ∈ s, if P a then 1 else 0 := by
  rw [← sum_filter]
  simp

/-- Number of triangles of a family using the side e. -/
def hits (s : T → Finset E) (H : Finset T) (e : E) :=
  (H.filter fun t => e ∈ s t).card

/-- Each site is counted separately on each of the first two levels. -/
def atLeast [Fintype V] (A : Finset (V × C)) (i : ℕ) :=
  univ.filter fun v : V => i ≤ (A.filter fun p => p.1 = v).card

/-- Conditions expressed only in terms of slots and sides.
The three outer edges have no endpoint in V. The sparsity hypothesis
is the planar edge bound applied after adjoining the three outer sites. -/
structure Data (T V E C : Type) [Fintype T] [Fintype E] where
  slots : T → Finset (V × C)
  side : T → Finset E
  ends : E → Finset V
  rim : Finset E
  triple : ∀ t, (side t).card = 3
  twice : ∀ e, hits side univ e ≤ 2
  boundary : rim.card = 3
  empty : ∀ e ∈ rim, ends e = ∅
  single : ∀ e ∈ rim, hits side univ e ≤ 1
  missing : ∃ e ∈ rim, hits side univ e = 0
  sparse : ∀ U : Finset V, (univ.filter fun e => ends e ⊆ U).card ≤ 3*U.card + 3
  corner : ∀ t e, e ∈ side t → ∀ v ∈ ends e, ∃ c, (v,c) ∈ slots t
  different : ∀ t u e, t ≠ u → e ∈ side t → e ∈ side u →
    ∀ v ∈ ends e, ∀ c, (v,c) ∈ slots t → (v,c) ∉ slots u

variable [Fintype T] [Fintype E] [Fintype V] (d : Data T V E C)

def levels (H : Finset T) (i : ℕ) :=
  univ.filter fun e => i ≤ hits d.side H e

omit [Fintype V] in
theorem hits_le (H : Finset T) (e : E) :
    hits d.side H e ≤ hits d.side univ e := by
  apply card_le_card
  intro a h
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩

omit [Fintype V] in
theorem side_count (H : Finset T) :
    (levels d H 1).card + (levels d H 2).card = 3*H.card := by
  have tri : ∑ e, hits d.side H e = 3*H.card := by
    unfold hits
    simp_rw [count_if]
    rw [sum_comm]
    have term (t : T) : (∑ e, if e ∈ d.side t then 1 else 0) = (3 : ℕ) := by
      rw [← count_if, filter_mem_eq_inter, univ_inter]
      exact d.triple t
    simp_rw [term]
    simp [Nat.mul_comm]
  unfold levels
  rw [count_if, count_if, ← sum_add_distrib, ← tri]
  refine sum_congr rfl ?_
  intro e _
  have := (hits_le d H e).trans (d.twice e)
  split <;> split <;> omega

theorem supported (H : Finset T) (i : ℕ) (hi : i = 1 ∨ i = 2) :
    levels d H i ⊆
      univ.filter fun e => d.ends e ⊆ atLeast (H.biUnion d.slots) i := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have inc := (mem_filter.mp he).2
  change i ≤ (H.filter fun t => e ∈ d.side t).card at inc
  let A := (H.biUnion d.slots).filter fun p => p.1 = v
  have includeSlot (t : T) (ht : t ∈ H) (c : C) (h : (v,c) ∈ d.slots t) :
      (v,c) ∈ A := mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,ht,h⟩, rfl⟩
  change i ≤ A.card
  rcases hi with rfl | rfl
  · obtain ⟨t,h⟩ := card_pos.mp inc
    obtain ⟨ht,he'⟩ := mem_filter.mp h
    obtain ⟨c,hc⟩ := d.corner t e he' v hv
    exact card_pos.mpr ⟨_, includeSlot t ht c hc⟩
  · obtain ⟨t,h,u,k,ne⟩ := one_lt_card.mp inc
    obtain ⟨ht,he'⟩ := mem_filter.mp h
    obtain ⟨hu,hf'⟩ := mem_filter.mp k
    obtain ⟨c,hc⟩ := d.corner t e he' v hv
    obtain ⟨b,hb⟩ := d.corner u e hf' v hv
    refine one_lt_card.mpr ⟨_, includeSlot t ht c hc, _, includeSlot u hu b hb, ?_⟩
    intro eq
    exact d.different t u e ne he' hf' v hv c hc (eq.symm ▸ hb)

theorem capacity (H : Finset T) :
    H.card ≤ (atLeast (H.biUnion d.slots) 1).card +
      (atLeast (H.biUnion d.slots) 2).card := by
  have count (i : ℕ) (hi : i = 1 ∨ i = 2) (B : Finset E) (hb : B ⊆ d.rim)
      (bound : ∀ e ∈ B, hits d.side univ e < i) :
      (levels d H i).card + B.card ≤ 3*(atLeast (H.biUnion d.slots) i).card + 3 := by
    have dis : Disjoint (levels d H i) B := by
      apply disjoint_left.mpr
      intro e he h
      exact (Nat.not_le.mpr (bound e h)) ((mem_filter.mp he).2.trans (hits_le d H e))
    rw [← card_union_of_disjoint dis]
    apply le_trans _ (d.sparse _)
    apply card_le_card
    refine union_subset (supported d H i hi) ?_
    intro e he
    exact mem_filter.mpr ⟨mem_univ e, by rw [d.empty e (hb he)]; exact empty_subset _⟩
  obtain ⟨e,he,zero⟩ := d.missing
  have h1 := count 1 (.inl rfl) {e} (singleton_subset_iff.mpr he) (by
    intro a ha
    rw [mem_singleton.mp ha, zero]
    decide)
  have h2 := count 2 (.inr rfl) d.rim (Subset.refl _) (fun a ha => Nat.lt_succ_of_le (d.single a ha))
  rw [card_singleton] at h1
  rw [d.boundary] at h2
  have := side_count d H
  omega


section Fillers
variable [Fintype C]

/-- Include |palette|-2 extra requests per site. -/
def padded (s : T → Finset (V × C)) (k : ℕ) :
    T ⊕ (V × Fin k) → Finset (V × C)
  | .inl t => s t
  | .inr p => univ.filter fun a => a.1 = p.1

omit [Fintype C] in
private theorem sum_first (s : Finset (V × C)) :
    s.card = ∑ v : V, (s.filter fun a => a.1 = v).card :=
  card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)

private theorem first_card (v : V) :
    (univ.filter fun a : V × C => a.1 = v).card = Fintype.card C := by
  have im : (univ.filter fun a : V × C => a.1 = v) = univ.image (Prod.mk v) := by
    ext ⟨u,c⟩
    simp [eq_comm]
  rw [im, card_image_of_injective _ (by intro x y h; exact congrArg Prod.snd h), card_univ]

omit [Fintype T] in
private theorem pad_capacity (s : T → Finset (V × C)) (k : ℕ)
    (size : Fintype.card C = k + 2)
    (I : Finset (T ⊕ V × Fin k)) (v : V) :
    (if 1 ≤ ((I.toLeft.biUnion s).filter fun a => a.1 = v).card then 1 else 0) +
    (if 2 ≤ ((I.toLeft.biUnion s).filter fun a => a.1 = v).card then 1 else 0) +
    (I.toRight.filter fun a => a.1 = v).card ≤
    ((I.biUnion (padded s k)).filter fun a => a.1 = v).card := by
  let B := I.toRight.filter fun a => a.1 = v
  by_cases pos : B.Nonempty
  · obtain ⟨b,hb⟩ := pos
    obtain ⟨hb',eb⟩ := mem_filter.mp hb
    have sub : (univ.filter fun a : V × C => a.1 = v) ⊆
        ((I.biUnion (padded s k)).filter fun a => a.1 = v) := by
      intro p hp
      have ep := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨.inr b, mem_toRight.mp hb', ?_⟩, ep⟩
      exact mem_filter.mpr ⟨mem_univ p, ep.trans eb.symm⟩
    have room := card_le_card sub
    rw [first_card, size] at room
    have small : (I.toRight.filter fun a => a.1 = v).card ≤ k := by
      have h : (I.toRight.filter fun a => a.1 = v) ⊆
          (univ.filter fun a : V × Fin k => a.1 = v) := by
        intro a ha
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
      have h' := card_le_card h
      rwa [first_card, Fintype.card_fin] at h'
    split <;> split <;> omega
  · have zero : (I.toRight.filter fun a => a.1 = v).card = 0 :=
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have sub : ((I.toLeft.biUnion s).filter fun a => a.1 = v) ⊆
        ((I.biUnion (padded s k)).filter fun a => a.1 = v) := by
      intro p hp
      obtain ⟨h,e⟩ := mem_filter.mp hp
      obtain ⟨a,ha,hp'⟩ := mem_biUnion.mp h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨.inl a, mem_toLeft.mp ha, hp'⟩, e⟩
    have := card_le_card sub
    split <;> split <;> omega

theorem padded_hall (k : ℕ) (size : Fintype.card C = k + 2)
    (I : Finset (T ⊕ V × Fin k)) :
    I.card ≤ (I.biUnion (padded d.slots k)).card := by
  rw [← card_toLeft_add_card_toRight]
  refine le_trans (Nat.add_le_add_right (capacity d I.toLeft) _) ?_
  unfold atLeast
  rw [count_if, count_if, sum_first I.toRight, sum_first (I.biUnion _),
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum (fun v _ => pad_capacity d.slots k size I v)

theorem choose (size : 2 ≤ Fintype.card C) (total : Fintype.card T = 2*Fintype.card V) :
    ∃ f : T → V × C, Function.Injective f ∧ (∀ t, f t ∈ d.slots t) ∧
      ∀ v, (univ.filter fun t => (f t).1 = v).card = 2 := by
  let k := Fintype.card C - 2
  have full : Fintype.card C = k + 2 := by unfold k; omega
  obtain ⟨g,inj,ok⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' (padded d.slots k)).mp
      (padded_hall d k full)
  have bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,?_⟩
    rw [Fintype.card_sum, total, Fintype.card_prod, Fintype.card_fin, Fintype.card_prod,
      full, Nat.mul_add]
    rw [Nat.mul_comm 2, Nat.add_comm]
  refine ⟨fun t => g (.inl t), fun _ _ e => Sum.inl.inj (inj e), fun t => ok (.inl t),?_⟩
  intro v
  let A := univ.filter fun r => (g r).1 = v
  have ha : A.card = Fintype.card C := by
    have im : A.image g = (univ.filter fun a : V × C => a.1 = v) := by
      ext a
      constructor
      · intro h
        obtain ⟨r,hr,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩
      · intro h
        obtain ⟨r,rfl⟩ := bij.2 a
        exact mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩, rfl⟩
    rw [← card_image_of_injective A inj, im, first_card]
  have left : A.toLeft = univ.filter fun t => (g (.inl t)).1 = v := by
    ext t
    simp [A]
  have right : A.toRight = univ.filter fun a : V × Fin k => a.1 = v := by
    ext p
    have tag : (g (.inr p)).1 = p.1 := (mem_filter.mp (ok (.inr p))).2
    simp [A, tag]
  have cnt := card_toLeft_add_card_toRight (u := A)
  rw [left, right, first_card, Fintype.card_fin, ha, full] at cnt
  exact Nat.add_right_cancel (cnt.trans (Nat.add_comm k 2))

end Fillers

end CornerAssignment
#print axioms CornerAssignment.side_count
#print axioms CornerAssignment.supported
#print axioms CornerAssignment.capacity
#print axioms CornerAssignment.padded_hall
#print axioms CornerAssignment.choose
