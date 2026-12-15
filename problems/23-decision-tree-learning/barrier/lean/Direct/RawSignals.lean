import Direct.Slots
import Direct.RefinementMass

/-!
Force an actual signed term by assigning only free signal bits. A
touched routing word is included among forbidden positions. For
any affine graph of the remaining bits the same free assignment
has the corresponding uniform mass.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Slots
open Pivots Graphs

variable {m h : ℕ} {I Owner : Type}

def watch (r : Rank m) (a : Term m) : Finset (Pos m) :=
  univ.filter fun p =>
    p.1 = a.bucket ∨ (∀ j ∈ a.half, r p.1 a.bucket p.2 ≤ r a.bucket p.1 j)

def signals (D : Blocks (Pos m) I h) (x : Input I) : Pos m → Bool :=
  fun p => decide (∀ i ∈ D.whole p, x i = true)

theorem on_iff {D : Blocks (Pos m) I h} {x : Input I} {p : Pos m} :
    signals D x p = true ↔ ∀ i ∈ D.whole p, x i = true := by
  simp [signals]

theorem from_watch (r : Rank m) (a : Term m) (X : Pos m → Bool)
    (observed : ∀ p ∈ watch r a, X p = true ↔ p ∈ positive a) :
    satisfied r a X := by
  constructor
  · intro j
    have need : (a.bucket,j) ∈ watch r a :=
      mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
    rw [observed _ need,pos_iff]
    simp
  intro b ne i le
  have need : (b,i) ∈ watch r a :=
    mem_filter.mpr ⟨mem_univ _,Or.inr le⟩
  apply Bool.eq_false_iff.mpr
  intro hit
  exact ne (pos_iff.mp ((observed _ need).mp hit)).1.symm

variable [DecidableEq I] (D : Blocks (Pos m) I h)
    {C : Finset (Input I)} {P : Finset I}

/-- T collects the positions with some unavailable bit, whether from
the signal or from the associated routing word. -/
theorem force_signals (r : Rank m) (a : Term m) (clear : ∀ p ∈ positive a,
    ∀ i ∈ D.whole p, i ∉ P) (protectedBits : Protected D C P) :
    ∃ (T : Finset I) (z : Input I), T ⊆ (watch r a).biUnion D.whole ∧
      T.card ≤ (watch r a).card * (2*h) ∧
      (∀ i ∈ T, i ∉ P) ∧ ∀ x ∈ C, Agrees T x z → satisfied r a (signals D x) := by
  let W := (watch r a).biUnion D.whole
  let T := W \ P
  let Y := (positive a).biUnion D.whole
  let z : Input I := fun i => decide (i ∈ Y)
  have cost : T.card ≤ (watch r a).card * (2*h) := by
    have sub : T ⊆ W := sdiff_subset
    exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun j _ => (D.length j).le))
  refine ⟨T,z,sdiff_subset,cost,fun i hi => (mem_sdiff.mp hi).2,?_⟩
  intro x hx agree
  apply from_watch
  intro p hp
  simp only [on_iff]
  constructor
  · intro active
    by_contra missing
    by_cases all : D.whole p ⊆ P
    · obtain ⟨i,hi,zero⟩ := protectedBits p all
      have falseEq : true = false := (active i hi).symm.trans (zero x hx)
      contradiction
    obtain ⟨i,hi,free⟩ := not_subset.mp all
    have pin : i ∈ T := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p,hp,hi⟩,free⟩
    have no : i ∉ Y := by
      intro yes
      obtain ⟨j,hj,here⟩ := mem_biUnion.mp yes
      have ne : p ≠ j := fun e => missing (e.symm ▸ hj)
      exact disjoint_left.mp (D.disjoint p j ne) hi here
    have eq := (active i hi).symm.trans (agree i pin)
    simp [z,no] at eq
  intro on i hi
  have pin : i ∈ T :=
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p,hp,hi⟩,clear p on i hi⟩
  have yes : i ∈ Y := mem_biUnion.mpr ⟨p,on,hi⟩
  rw [agree _ pin]
  exact decide_eq_true yes

theorem force_mass (r : Rank m) (g : Graph C P) (protectedBits : Protected D C P)
    (touched : Finset (Pos m)) (hit : ∀ p, ∀ i ∈ D.whole p, i ∈ P → p ∈ touched)
    (pos : 0 < m) (sparse : touched.card < (m+m)*m) :
    ∃ a : Term m, first a ∉ touched ∧
      C.card ≤ (C.filter fun x => satisfied r a (signals D x)).card *
        2^((watch r a).card * (2*h)) := by
  obtain ⟨a,miss⟩ := room pos touched sparse
  have free : ∀ p ∈ positive a, ∀ i ∈ D.whole p, i ∉ P :=
    fun p hp i hi bad => disjoint_left.mp miss hp (hit p i hi bad)
  obtain ⟨T,z,_,small,pins,force⟩ := force_signals D r a free protectedBits
  refine ⟨a,disjoint_left.mp miss (route_in a),?_⟩
  have sub : (C.filter fun x => Agrees T x z) ⊆ C.filter (fun x => satisfied r a (signals D x)) := by
    intro x hx
    obtain ⟨mem,ag⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,force x mem ag⟩
  exact (refill g pins z).trans
    (Nat.mul_le_mul (card_le_card sub) (Nat.pow_le_pow_right (by decide) small))

end Direct.Slots
