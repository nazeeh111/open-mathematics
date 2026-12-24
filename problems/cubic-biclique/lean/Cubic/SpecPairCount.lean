import Cubic.Account
import Cubic.Facts

/-!
# Counting edges at two pairs of residual neighbours

Each pair contains one internal edge and both its vertices have degree two.
Summing the degrees over either pair leaves two edge ends. If k of those
join the other pair, then exactly 2 − k go to vertices outside the two pairs.
-/

namespace Cubic.PairStep

open Finset Edges

variable {V : Type*} [DecidableEq V]

abbrev internal (L : Finset V) (e : V × V) : Prop := e.1 ∈ L ∧ e.2 ∈ L

abbrev crossing (L R : Finset V) (e : V × V) : Prop :=
  (e.1 ∈ L ∧ e.2 ∈ R) ∨ (e.1 ∈ R ∧ e.2 ∈ L)

abbrev external (L R : Finset V) (e : V × V) : Prop :=
  (e.1 ∈ L ∧ e.2 ∉ L ∪ R) ∨ (e.1 ∉ L ∪ R ∧ e.2 ∈ L)

noncomputable abbrev crossCount (F : Edges V) (L R : Finset V) : ℕ := (F.filter (crossing L R)).card

/-- Counts needed for both the original and the tilted prices. -/
structure Counts (F : Edges V) (L R : Finset V) : Prop where
  disj : Disjoint L R
  left : (F.filter (internal L)).card = 1
  right : (F.filter (internal R)).card = 1
  le_two : crossCount F L R ≤ 2
  from_left : (F.filter (external L R)).card = 2 - crossCount F L R
  from_right : (F.filter (external R L)).card = 2 - crossCount F L R

variable {F : Edges V} {L R : Finset V}

lemma side_cases (hd : Disjoint L R) (v : V) :
    (v ∈ L ∧ v ∉ R) ∨ (v ∉ L ∧ v ∈ R) ∨ (v ∉ L ∧ v ∉ R) := by
  by_cases hl : v ∈ L
  · exact Or.inl ⟨hl, disjoint_left.mp hd hl⟩
  by_cases hr : v ∈ R
  · exact Or.inr (Or.inl ⟨hl, hr⟩)
  · exact Or.inr (Or.inr ⟨hl, hr⟩)

private lemma filter_pair (he : F.Simple) {a b : V} (ha : (a,b) ∈ F) :
    F.filter (internal {a,b}) = {(a,b)} := by
  ext ⟨i,j⟩
  simp only [mem_filter, internal, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h,hi,hj⟩
    have hn : i ≠ j := (he _ h).1
    have hr : (b,a) ∉ F := (he _ ha).2
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hn rfl).elim
    · exact ⟨rfl,rfl⟩
    · exact (hr h).elim
    · exact (hn rfl).elim
  · rintro ⟨rfl,rfl⟩
    exact ⟨ha,Or.inl rfl,Or.inr rfl⟩

private lemma one_internal (he : F.Simple) (hl : L.card = 2)
    (ha : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → F.Adj i j) :
    (F.filter (internal L)).card = 1 := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hl
  rcases ha a (by simp) b (by simp) hab with h | h
  · rw [filter_pair he h, card_singleton]
  · rw [pair_comm a b, filter_pair he h, card_singleton]

variable [Fintype V]

private lemma count_ends (he : F.Simple) (hd : Disjoint L R) (hl : L.card = 2)
    (hg : ∀ v ∈ L, F.deg v = 2) (hi : (F.filter (internal L)).card = 1) :
    crossCount F L R + (F.filter (external L R)).card = 2 := by
  let f : V → ℕ := fun v => if v ∈ L then 1 else 0
  have ends (e : V × V) (_ : e ∈ F) :
      f e.1 + f e.2 = (if internal L e then 2 else 0) +
        (if crossing L R e then 1 else 0) + (if external L R e then 1 else 0) := by
    rcases side_cases hd e.1 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      rcases side_cases hd e.2 with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
        simp [internal, crossing, external, f, h₁, h₂, h₃, h₄]
  have vertex (v : V) (_ : v ∈ univ) :
      F.deg v • f v = if v ∈ L then 2 else 0 := by
    by_cases h : v ∈ L
    · simp [f, h, hg v h]
    · simp [f, h]
  have eq := sum_ends he f
  rw [sum_congr rfl ends, sum_congr rfl vertex, sum_add_distrib, sum_add_distrib,
    ← sum_filter, ← sum_filter, ← sum_filter, ← sum_filter] at eq
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, hi, filter_univ_mem, hl] at eq
  change 1 * 2 + crossCount F L R + (F.filter (external L R)).card = 2 * 2 at eq
  omega

lemma counts (he : F.Simple) (hd : Disjoint L R) (hl : L.card = 2) (hr : R.card = 2)
    (ha : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → F.Adj i j)
    (hb : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → F.Adj i j)
    (hf : ∀ v ∈ L, F.deg v = 2) (hg : ∀ v ∈ R, F.deg v = 2) :
    Counts F L R := by
  have hi := one_internal he hl ha
  have hj := one_internal he hr hb
  have a := count_ends he hd hl hf hi
  have b := count_ends he hd.symm hr hg hj
  have eq : F.filter (crossing R L) = F.filter (crossing L R) := by
    ext e
    simp only [mem_filter, crossing, or_comm]
  have e : crossCount F R L = crossCount F L R := congrArg Finset.card eq
  rw [e] at b
  exact ⟨hd, hi, hj, by omega, by omega, by omega⟩

end Cubic.PairStep
