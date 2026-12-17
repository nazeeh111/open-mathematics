import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

/-!
A small, partial elimination algorithm. A successful run certifies a rank over
*every* field. Each step either leaves the span alone or exhibits a new unit
pivot after clearing all the old pivot coordinates. No division or conversion
from a rank over the rationals is involved.
-/

namespace FlagPersistence

open Submodule Module

/-- A signed column with entries in {-1, 0, 1}. Where both bits are set the
coordinate is zero. The algorithm need not trust an invariant about the input. -/
structure Column where
  pos : ℕ
  neg : ℕ
  deriving DecidableEq, Repr

abbrev Rows := List (ℕ × Column)

def Column.flip (c : Column) : Column := ⟨c.neg, c.pos⟩

def Column.plus (a b : Column) : Option Column :=
  if a.pos &&& b.pos = 0 ∧ a.neg &&& b.neg = 0 then
    let p := a.pos ||| b.pos
    let q := a.neg ||| b.neg
    let c := p &&& q
    some ⟨p ^^^ c, q ^^^ c⟩
  else none

def cancelAt (r : Column) (p : ℕ × Column) : Option Column :=
  if r.pos.testBit p.1 = r.neg.testBit p.1 then some r
  else if r.pos.testBit p.1 = p.2.pos.testBit p.1 then r.plus p.2.flip
  else r.plus p.2

def eliminate : Rows → Column → Option Column
  | [], x => some x
  | p :: b, x => (eliminate b x).bind (fun r => cancelAt r p)

def extend (n : ℕ) (b : Rows) (r : Column) : Option Rows :=
  if r.pos = 0 ∧ r.neg = 0 then some b
  else
    let i := (r.pos ||| r.neg).log2
    if i < n ∧ r.pos.testBit i ≠ r.neg.testBit i ∧
        (b.all fun p => r.pos.testBit p.1 == r.neg.testBit p.1) = true then
      some ((i, r) :: b)
    else none

def put (n : ℕ) (b : Rows) (x : Column) : Option Rows :=
  (eliminate b x).bind (extend n b)

def appendColumns (n : ℕ) : Rows → List Column → Option Rows
  | b, [] => some b
  | b, c :: cs => (put n b c).bind (fun b' => appendColumns n b' cs)

variable (K : Type*) [Field K] (n : ℕ)

def vector (c : Column) : Fin n → K :=
  fun i => (if c.pos.testBit i.val then 1 else 0) -
    (if c.neg.testBit i.val then 1 else 0)

def columns (xs : List Column) : Submodule K (Fin n → K) :=
  span K (vector K n '' {x | x ∈ xs})

theorem vector_flip (c : Column) : vector K n c.flip = -vector K n c := by
  ext i
  change ((if c.neg.testBit i.val then (1 : K) else 0) -
    (if c.pos.testBit i.val then 1 else 0)) =
    -((if c.pos.testBit i.val then 1 else 0) - (if c.neg.testBit i.val then 1 else 0))
  exact (neg_sub _ _).symm

private lemma bit_add (p q r s : Bool)
    (hp : (p && r) = false) (hq : (q && s) = false) :
    let a := p || r
    let b := q || s
    let t := a && b
    (if a ^^ t then (1 : K) else 0) - (if b ^^ t then 1 else 0) =
      ((if p then 1 else 0) - (if q then 1 else 0)) +
      ((if r then 1 else 0) - (if s then 1 else 0)) := by
  cases p <;> cases q <;> cases r <;> cases s <;> simp_all

theorem vector_plus {a b c : Column} (h : a.plus b = some c) :
    vector K n c = vector K n a + vector K n b := by
  unfold Column.plus at h
  split at h
  · rename_i ok
    cases h
    ext i
    have hp := congrArg (fun t : ℕ => t.testBit i.val) ok.1
    have hn := congrArg (fun t : ℕ => t.testBit i.val) ok.2
    simp only [Nat.testBit_and, Nat.zero_testBit] at hp hn
    simp only [vector, Pi.add_apply, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
    exact bit_add K _ _ _ _ hp hn
  · contradiction

theorem columns_nil : columns K n [] = ⊥ := by simp [columns]

theorem columns_cons (x : Column) (xs : List Column) :
    columns K n (x :: xs) = (K ∙ vector K n x) ⊔ columns K n xs := by
  have e : {y | y ∈ x :: xs} = insert x {y | y ∈ xs} := by ext; simp
  rw [columns, e, Set.image_insert_eq, span_insert, columns]

/-- The pivot coordinate evaluations jointly separate the current subspace.
This suffices for the dimension argument without assuming reduced row form. -/
structure Represents (b : Rows) (W : Submodule K (Fin n → K)) : Prop where
  size : finrank K W = b.length
  inside : ∀ p ∈ b, vector K n p.2 ∈ W
  separates : ∀ y ∈ W, (∀ p ∈ b, ∀ i : Fin n, i.val = p.1 → y i = 0) → y = 0

theorem empty_represents : Represents K n [] ⊥ where
  size := by simp
  inside := by simp
  separates := by simp

variable {K n}
variable {W : Submodule K (Fin n → K)} {b b' : Rows}

private theorem cancel_sub_mem {p : ℕ × Column} (hp : vector K n p.2 ∈ W)
    {x y : Column} (he : cancelAt x p = some y) :
    vector K n y - vector K n x ∈ W := by
  unfold cancelAt at he
  split at he
  · cases he
    simp
  · split at he
    · rw [vector_plus K n he, vector_flip, add_sub_cancel_left]
      exact W.neg_mem hp
    · rw [vector_plus K n he, add_sub_cancel_left]
      exact hp

private theorem eliminate_sub_mem (inside : ∀ p ∈ b, vector K n p.2 ∈ W)
    {x y : Column} (he : eliminate b x = some y) :
    vector K n y - vector K n x ∈ W := by
  induction b generalizing y with
  | nil =>
    simp only [eliminate, Option.some.injEq] at he
    subst y
    simp
  | cons p b ih =>
    rw [eliminate, Option.bind_eq_some_iff] at he
    obtain ⟨r, hr, hy⟩ := he
    have a := cancel_sub_mem (inside p (by simp)) hy
    have c := ih (fun q hq => inside q (List.mem_cons_of_mem _ hq)) hr
    simpa only [sub_add_sub_cancel] using W.add_mem a c

private theorem span_change {x y : Fin n → K} (h : y - x ∈ W) :
    W ⊔ (K ∙ x) = W ⊔ (K ∙ y) := by
  apply le_antisymm
  · refine sup_le le_sup_left (span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    have hy : y ∈ W ⊔ (K ∙ y) := mem_sup_right (mem_span_singleton_self y)
    simpa using (W ⊔ (K ∙ y)).sub_mem hy (mem_sup_left h)
  · refine sup_le le_sup_left (span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    have hx : x ∈ W ⊔ (K ∙ x) := mem_sup_right (mem_span_singleton_self x)
    simpa using (W ⊔ (K ∙ x)).add_mem (mem_sup_left h) hx

private theorem Represents.grow (hb : Represents K n b W) {r : Column} (i : Fin n)
    (hi : vector K n r i ≠ 0)
    (hz : ∀ p ∈ b, ∀ j : Fin n, j.val = p.1 → vector K n r j = 0) :
    Represents K n ((i.val, r) :: b) (W ⊔ (K ∙ vector K n r)) := by
  have fresh : vector K n r ∉ W := by
    intro h
    apply hi
    rw [hb.separates _ h hz]
    rfl
  constructor
  · rw [Submodule.finrank_sup_span_singleton fresh, hb.size, List.length_cons]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact mem_sup_left (hb.inside p hp)
  · intro y hy he
    obtain ⟨w, hw, z, hz', rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have ew : w = 0 := by
      apply hb.separates _ hw
      intro p hp j hj
      have ht := he p (List.mem_cons_of_mem _ hp) j hj
      simpa only [Pi.add_apply, Pi.smul_apply, hz p hp j hj, smul_zero, add_zero] using ht
    have h0 := he (i.val, r) (by simp) i rfl
    simp only [ew, zero_add, Pi.smul_apply, smul_eq_mul] at h0
    have et := (mul_eq_zero.mp h0).resolve_right hi
    simp [ew, et]

theorem Represents.put (hb : Represents K n b W) {x : Column}
    (h : FlagPersistence.put n b x = some b') :
    Represents K n b' (W ⊔ (K ∙ vector K n x)) := by
  rw [FlagPersistence.put, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, he⟩ := h
  rw [span_change (eliminate_sub_mem hb.inside hr)]
  unfold extend at he
  split at he
  · rename_i both
    cases he
    have e : vector K n r = 0 := by ext; simp [vector, both.1, both.2]
    simpa only [e, span_zero_singleton, sup_bot_eq] using hb
  · dsimp only at he
    split at he
    · rename_i test
      cases he
      apply hb.grow ⟨_, test.1⟩
      · have hne := test.2.1
        simp only [vector]
        split <;> split <;> simp_all
      · intro p hp j hj
        have hzero := List.all_eq_true.mp test.2.2 p hp
        simp only [beq_iff_eq] at hzero
        simp [vector, hj, hzero]
    · contradiction

theorem Represents.append (hb : Represents K n b W) {xs : List Column}
    (h : appendColumns n b xs = some b') :
    Represents K n b' (W ⊔ columns K n xs) := by
  induction xs generalizing W b with
  | nil =>
    simp only [appendColumns, Option.some.injEq] at h
    subst b'
    simpa only [columns_nil, sup_bot_eq] using hb
  | cons c cs ih =>
    rw [appendColumns, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, ht'⟩ := h
    rw [columns_cons, ← sup_assoc]
    exact ih (hb.put ht) ht'

end FlagPersistence
