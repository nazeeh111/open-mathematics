import Direct.SectionPrice

/-!
# Trying every assignment on a candidate support

A trial consists of the chosen blocks and one Boolean word on their union.
The choice of no blocks contributes exactly one trial. Equal decoded outputs
are counted once.
-/

open Finset
namespace Direct.Section.Price

variable {X : Type*} [DecidableEq X] {J S : Finset (Finset X)} {b p q : ℕ}

abbrev Trial (X : Type*) [DecidableEq X] :=
  (S : Finset (Finset X)) × (S.biUnion id → Bool)

def trials (J : Finset (Finset X)) (b : ℕ) : Finset (Trial X) :=
  (small J card b).sigma fun _ => univ

theorem mem_trials {u : S.biUnion id → Bool} :
    (⟨S, u⟩ : Trial X) ∈ trials J b ↔ S ⊆ J ∧ ∑ C ∈ S, C.card ≤ b := by
  simp only [trials, mem_sigma, mem_univ, and_true, mem_small]

/-- For disjoint blocks the total width test is exactly a test on the union. -/
theorem mem_trials_iff (disj : (J : Set (Finset X)).PairwiseDisjoint id)
    {u : S.biUnion id → Bool} :
    (⟨S, u⟩ : Trial X) ∈ trials J b ↔ S ⊆ J ∧ (S.biUnion id).card ≤ b := by
  rw [mem_trials]
  refine and_congr_right fun sub => ?_
  rw [card_biUnion (disj.subset (show (S : Set (Finset X)) ⊆ J from sub))]
  rfl

theorem trials_card_le (J : Finset (Finset X)) (b : ℕ) :
    (trials J b).card ≤ (small J card b).card * 2 ^ b := by
  rw [trials, card_sigma, ← Nat.nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro S hS
  rw [cube_card]
  exact Nat.pow_le_pow_right (by decide) (card_biUnion_le.trans (mem_small.mp hS).2)

theorem trials_bound [Fintype X] {E : Finset (X → Bool)}
    (disj : (J : Set (Finset X)).PairwiseDisjoint id)
    (miss : ∀ C ∈ J, ∃ u, u ∉ projection E C)
    (dense : p * 2 ^ Fintype.card X ≤ q * E.card) (b : ℕ) :
    (trials J b).card * p ≤ 2 ^ (b + b) * q := by
  calc
    _ ≤ (small J card b).card * 2 ^ b * p := Nat.mul_le_mul_right _ (trials_card_le _ _)
    _ = (small J card b).card * p * 2 ^ b := Nat.mul_right_comm _ _ _
    _ ≤ 2 ^ b * q * 2 ^ b := Nat.mul_le_mul_right _ (small_bound disj miss dense b)
    _ = _ := by rw [Nat.mul_right_comm, ← pow_add]

/-- Overwrite exactly the union of the selected blocks. -/
def overwrite (t : Trial X) (x : X → Bool) : X → Bool :=
  fun i => if hi : i ∈ t.1.biUnion id then t.2 ⟨i, hi⟩ else x i

/-- A desired overwrite can be tried without knowing a full witness. -/
theorem can_overwrite (disj : (J : Set (Finset X)).PairwiseDisjoint id)
    (sub : S ⊆ J) (bound : (S.biUnion id).card ≤ b) (y : X → Bool) :
    ∃ t ∈ trials J b, ∀ x i, overwrite t x i = if i ∈ S.biUnion id then y i else x i := by
  refine ⟨⟨S, fun i => y i⟩, (mem_trials_iff disj).mpr ⟨sub, bound⟩, ?_⟩
  intro x i
  by_cases h : i ∈ S.biUnion id <;> simp [overwrite, h]

end Direct.Section.Price
