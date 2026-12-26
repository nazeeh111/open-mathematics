import Direct.TollCount

/-! Partition a weighted sum of negative terms according to a specified position. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {J : Type} [DecidableEq J] [Fintype J] {q : Fb J} {i : J}
    {p r : J → ℕ}

def amount (p : J → ℕ) (A : Finset J) := ∏ j ∈ A, p j
def budget (q : Fb J) (p : J → ℕ) : ℕ := ∑ A ∈ zeros q, amount p A
def pass (q : Fb J) (p : J → ℕ) (i : J) : ℕ :=
  ∑ A ∈ (zeros q).filter (fun A => i ∈ A), amount p (A.erase i)
def omitSlot (q : Fb J) (p : J → ℕ) (i : J) : ℕ :=
  ∑ A ∈ (zeros q).filter (fun A => i ∉ A), amount p A

omit [Fintype J] [DecidableEq J] in
theorem price_same {A : Finset J} (e : ∀ j, j ≠ i → r j = p j) (no : i ∉ A) :
    amount r A = amount p A :=
  prod_congr rfl (fun j hj => e j (by rintro rfl; exact no hj))

theorem decompose (q : Fb J) (i : J) (e : ∀ j, j ≠ i → r j = p j) :
    budget q r = r i * pass q p i + omitSlot q p i := by
  unfold budget pass omitSlot
  rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases inside : i ∈ A
  · rw [if_pos inside,if_neg (not_not.mpr inside),Nat.add_zero]
    rw [← price_same e (show i ∉ A.erase i by simp)]
    exact (mul_prod_erase _ _ inside).symm
  rw [if_neg inside,if_pos inside,Nat.mul_zero,Nat.zero_add]
  exact price_same e inside

theorem parts (q : Fb J) (p : J → ℕ) (i : J) :
    budget q p = p i * pass q p i + omitSlot q p i :=
  decompose q i (fun _ _ => rfl)

theorem omit_bound (q : Fb J) (p : J → ℕ) (i : J) :
    omitSlot q p i ≤ budget (atBit q i true) p := by
  apply sum_le_sum_of_subset
  intro A a
  obtain ⟨z,t⟩ := mem_filter.mp a
  exact mem_zeros.mpr (negative_right (mem_zeros.mp z) t)

theorem pass_bound (q : Fb J) (p : J → ℕ) (i : J) :
    pass q p i ≤ budget (atBit q i false) p := by
  let B := (zeros q).filter (fun A => i ∈ A)
  let del := fun A : Finset J => A.erase i
  have inj : Set.InjOn del (↑B) := by
    intro X hx Y hy e
    rw [← insert_erase (mem_filter.mp hx).2,← insert_erase (mem_filter.mp hy).2]
    exact congrArg (insert i) e
  have sub : B.image del ⊆ zeros (atBit q i false) := by
    intro A h
    obtain ⟨C,u,rfl⟩ := mem_image.mp h
    exact mem_zeros.mpr (negative_left (mem_zeros.mp (mem_filter.mp u).1) (mem_filter.mp u).2)
  have bound := sum_le_sum_of_subset (f := amount p) sub
  rw [sum_image inj] at bound
  exact bound

end Direct.Toll
