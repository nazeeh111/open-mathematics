import Barrier.Cube

/-! Starting from a set of pinned physical bits, close up the logical
rows with too many unavailable coordinates. Every run of the finite
marking procedure ends within the asserted charge. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Storage
set_option maxHeartbeats 1800000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {d N : ℕ} {L A M : Finset J} {R : J → Finset I} {S : Finset I}

/-- All assertions are deterministic here. Expansion will be obtained
from the random layout in the paper. -/
structure Layout (d N : ℕ) (R : J → Finset I) (L : Finset J) : Prop where
  pos : 0 < d
  many : 0 < N
  width : ∀ j ∈ L, (R j).card ≤ d
  covers : ∀ A ⊆ L, A.card ≤ N → 31*(d*A.card) ≤ 32*(A.biUnion R).card

def locked (R : J → Finset I) (S : Finset I) (M : Finset J) :=
  S ∪ M.biUnion R

structure Invariant (d N : ℕ) (R : J → Finset I) (L : Finset J)
    (S : Finset I) (M : Finset J) : Prop where
  sub : M ⊆ L
  count : M.card ≤ N
  uses : 4*((M.biUnion R) \ S).card ≤ 3*(d*M.card)

def addable (d : ℕ) (R : J → Finset I) (L : Finset J) (S : Finset I)
    (M : Finset J) (j : J) :=
  j ∈ L ∧ j ∉ M ∧ d ≤ 4*(R j ∩ locked R S M).card

def mark (d : ℕ) (R : J → Finset I) (L : Finset J) (S : Finset I) (M : Finset J) :
    ℕ → Finset J
  | 0 => M
  | n+1 =>
    if h : ∃ j, addable d R L S M j then mark d R L S (insert h.choose M) n else M

omit [DecidableEq J] in
theorem Invariant.paid (layout : Layout d N R L) (inv : Invariant d N R L S M) :
    7*(d*M.card) ≤ 32*S.card := by
  have near := layout.covers M inv.sub inv.count
  have cost := inv.uses
  have part := card_sdiff_add_card_inter (M.biUnion R) S
  have le : ((M.biUnion R) ∩ S).card ≤ S.card := card_le_card inter_subset_right
  omega

theorem Invariant.step (layout : Layout d N R L) (small : 8*S.card ≤ d*N)
    (inv : Invariant d N R L S M) {j : J} (hit : addable d R L S M j) :
    Invariant d N R L S (insert j M) := by
  obtain ⟨jl,fresh,big⟩ := hit
  have many : 0 < d*N := Nat.mul_pos layout.pos layout.many
  have bill := inv.paid layout
  have less : M.card < N := by
    by_contra! h
    have high := Nat.mul_le_mul_left d h
    omega
  refine ⟨insert_subset jl inv.sub,by rw [card_insert_of_not_mem fresh];omega,?_⟩
  have contain : (insert j M).biUnion R \ S ⊆
      (M.biUnion R \ S) ∪ (R j \ locked R S M) := by
    intro i hi
    obtain ⟨mem,off⟩ := mem_sdiff.mp hi
    by_cases prev : i ∈ M.biUnion R
    · exact mem_union_left _ (mem_sdiff.mpr ⟨prev,off⟩)
    obtain ⟨k,hk,ik⟩ := mem_biUnion.mp mem
    have eq : k = j := (mem_insert.mp hk).resolve_right
      (fun mk => prev (mem_biUnion.mpr ⟨k,mk,ik⟩))
    subst k
    exact mem_union_right _ (mem_sdiff.mpr ⟨ik,by simp [locked,off,prev]⟩)
  have upper := (card_le_card contain).trans (card_union_le _ _)
  have diff := card_sdiff_add_card_inter (R j) (locked R S M)
  have width := layout.width j jl
  have previous := inv.uses
  rw [card_insert_of_not_mem fresh,Nat.mul_succ]
  omega

theorem stops (layout : Layout d N R L) (small : 8*S.card ≤ d*N)
    (inv : Invariant d N R L S M) (n : ℕ) (steps : L.card ≤ M.card+n) :
    let A := mark d R L S M n
    Invariant d N R L S A ∧ ∀ j, ¬addable d R L S A j := by
  induction n generalizing M with
  | zero =>
    refine ⟨inv,?_⟩
    rintro j ⟨jl,fresh,_⟩
    change j ∉ M at fresh
    have size := card_le_card (insert_subset jl inv.sub)
    rw [card_insert_of_not_mem fresh] at size
    omega
  | succ n ih =>
    rw [mark]
    split
    next ex =>
      apply ih (inv.step layout small ex.choose_spec)
      rw [card_insert_of_not_mem ex.choose_spec.2.1]
      omega
    next no =>
      exact ⟨inv,fun j m => no ⟨j,m⟩⟩

theorem close (layout : Layout d N R L) (small : 8*S.card ≤ d*N) :
    let B := mark d R L S ∅ L.card
    B ⊆ L ∧ d*B.card ≤ 5*S.card ∧
      ∀ j ∈ L \ B, 4*(R j ∩ locked R S B).card < d := by
  have init : Invariant d N R L S ∅ := ⟨empty_subset _,by simp,by simp⟩
  obtain ⟨inv,done⟩ := stops layout small init L.card (by simp)
  have cost := inv.paid layout
  refine ⟨inv.sub,by omega,?_⟩
  intro j h
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp h
  exact Nat.lt_of_not_ge fun big => done j ⟨mem,fresh,big⟩

end Direct.Storage
