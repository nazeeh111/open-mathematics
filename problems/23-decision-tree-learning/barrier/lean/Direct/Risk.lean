import Direct.Election
import Direct.Overflow
import Direct.Rare

/-! Exceptional sets before any graph restriction. The proof counts
a simultaneous pair of dense buckets on their disjoint union. -/

open Finset Direct.Slots UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Windows

variable {m k : ℕ}

def rich (x : Input (Pos m)) (i : Side m) := 64*(holes x (row i)).card ≤ m+m
def anyRich (x : Input (Pos m)) := ∃ i, rich x i
def twoRich (x : Input (Pos m)) := ∃ i j, j ≠ i ∧ rich x i ∧ rich x j

theorem rows {i j : Side m} (ne : j ≠ i) : Disjoint (row i) (row j) := by
  apply disjoint_left.mpr
  intro p hi hj
  exact ne ((in_row.mp hj).symm.trans (in_row.mp hi))

theorem sides (pos : 0 < k) (scale : m = 512*k) : Fintype.card (Side m) ≤ 2^(16*k) := by
  rw [Fintype.card_fin,scale]
  have h : k ≤ 2^k := (Nat.lt_two_pow_self (n := k)).le
  calc
    _ = 2^10*k := by omega
    _ ≤ 2^10*2^k := Nat.mul_le_mul_left _ h
    _ = 2^(10+k) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem one_row (scale : m = 512*k) (i : Side m) :
    Rare (fun x => rich x i) (768*k) := by
  unfold Rare
  refine dense _ (row i) (b := 16*k) ?_ ?_
  · rw [size_row]; omega
  intro x hx
  have a := (mem_filter.mp hx).2
  change 64*(holes x (row i)).card ≤ m+m at a
  omega

theorem two_rows (scale : m = 512*k) (p : Pos m) :
    Rare (fun x => p.2 ≠ p.1 ∧ rich x p.1 ∧ rich x p.2) (1536*k) := by
  by_cases ne : p.2 ≠ p.1
  · unfold Rare
    rw [mass_eq (fun x => p.2 ≠ p.1 ∧ rich x p.1 ∧ rich x p.2)]
    refine dense _ (row p.1 ∪ row p.2) (b := 32*k) ?_ ?_
    · rw [card_union_of_disjoint (rows ne),size_row,size_row]; omega
    intro x hx
    obtain ⟨_,_,a,b⟩ := mem_filter.mp hx
    unfold rich at a b
    rw [holes_union]
    exact (card_union_le _ _).trans (by omega)
  simp [Rare,mass,ne]

theorem one_bad (pos : 0 < k) (scale : m = 512*k) :
    Rare (anyRich (m := m)) (752*k) := by
  refine Rare.any (fun i x => rich x i) (fun _ hx => hx) (sides pos scale) ?_
  rw [show 752*k + 16*k = 768*k by omega]
  exact one_row scale

theorem two_bad (pos : 0 < k) (scale : m = 512*k) :
    Rare (twoRich (m := m)) (1504*k) := by
  have budget : Fintype.card (Pos m) ≤ 2^(32*k) := by
    rw [Fintype.card_prod,show 32*k = 16*k+16*k by omega,pow_add]
    exact Nat.mul_le_mul (sides pos scale) (sides pos scale)
  refine Rare.any (fun p : Pos m => fun x => p.2 ≠ p.1 ∧ rich x p.1 ∧ rich x p.2)
    (by rintro x ⟨i,j,h⟩; exact ⟨(i,j),h⟩) budget ?_
  rw [show 1504*k + 32*k = 1536*k by omega]
  exact two_rows scale

def Short (r : Rank m) := ∀ a, (watch r a).card ≤ 6*(m+m)
variable [NeZero (m+m)]

def burst (r : Rank m) (x : Input (Pos m)) :=
  ∃ i, ∃ S : Finset (Side m), m ≤ S.card ∧
    1000*(m+m) < ((rivals r i S).biUnion (seen x)).card

theorem no_spill {r : Rank m} (short : Short r) (pos : 0 < k) (scale : m = 512*k) :
    Rare (burst r) (50000*k) := by
  let J := Side m × Finset (Side m)
  let bad := fun (p : J) (x : Input (Pos m)) => m ≤ p.2.card ∧
    1000*(m+m) < ((rivals r p.1 p.2).biUnion (seen x)).card
  have budget : Fintype.card J ≤ 2^(16*k+(m+m)) := by
    unfold J
    rw [Fintype.card_prod,Fintype.card_finset,pow_add]
    refine Nat.mul_le_mul (sides pos scale) ?_
    rw [Fintype.card_fin]
  refine Rare.any bad (by rintro x ⟨i,S,h⟩; exact ⟨(i,S),h⟩) budget ?_
  intro p
  by_cases big : m ≤ p.2.card
  · have h := spill (rivals r p.1 p.2) (prefix_short short (by omega) big)
    unfold Rare
    rw [mass_eq (fun x => m ≤ p.2.card ∧ 1000*(m+m) < ((rivals r p.1 p.2).biUnion (seen x)).card)]
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega :
      50000*k + (16*k + (m+m)) ≤ 62*(m+m))) ?_) h
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩
  simp [Rare,mass,bad,big]

def conflict (r : Rank m) (x : Input (Pos m)) := twoRich x ∨ burst r x

theorem no_conflict {r : Rank m} (short : Short r) (pos : 0 < k) (scale : m = 512*k) :
    Rare (conflict r) (1503*k) :=
  Rare.union ((two_bad pos scale).weaken (by omega) fun _ h => h)
    ((no_spill short pos scale).weaken (by omega) fun _ h => h)

theorem untouched {r : Rank m} {x : Input (Pos m)} {i : Side m}
    (a : rich x i) (h : ¬conflict r x) : ¬blocked r x i := by
  rintro (⟨j,ne,b⟩|⟨S,big,over⟩)
  · exact h (.inl ⟨i,j,ne,a,b⟩)
  exact h (.inr ⟨i,S,big,over⟩)

end Direct.Windows
