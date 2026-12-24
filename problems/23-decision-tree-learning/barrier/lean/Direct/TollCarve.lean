import Direct.TollCap
import Direct.TollParts

/-! Propagate prices on entire negative certificates into both restricted families. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {J : Type} [DecidableEq J] [Fintype J] {q : Fb J} {i : J}
    {a : Finset J → ℕ} {p r : J → ℕ}

def value (a : Finset J → ℕ) (q : Fb J) (p : J → ℕ) :=
  ∑ N ∈ zeros q, amount p N * a N

def through (a : Finset J → ℕ) (q : Fb J) (p : J → ℕ) (i : J) :=
  ∑ N ∈ (zeros q).filter (fun A => i ∈ A), amount p (N.erase i) * a N

def around (a : Finset J → ℕ) (q : Fb J) (p : J → ℕ) (i : J) :=
  ∑ N ∈ (zeros q).filter (fun A => i ∉ A), amount p N * a N

theorem carve (a : Finset J → ℕ) (q : Fb J) (i : J) (e : ∀ j, j ≠ i → r j = p j) :
    value a q r = r i * through a q p i + around a q p i := by
  unfold value through around
  rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases inside : i ∈ A
  · rw [if_pos inside,if_neg (not_not.mpr inside),Nat.add_zero,← Nat.mul_assoc]
    rw [← price_same e (show i ∉ A.erase i by simp)]
    exact congrArg (fun t => t * a A) (mul_prod_erase _ _ inside).symm
  rw [if_neg inside,if_pos inside,Nat.mul_zero,Nat.zero_add,price_same e inside]

theorem cut_price (a : Finset J → ℕ) (q : Fb J) (p : J → ℕ) (i : J) :
    value a q p = p i * through a q p i + around a q p i :=
  carve a q i (fun _ _ => rfl)

theorem around_bound (a : Finset J → ℕ) (q : Fb J) (p : J → ℕ) (i : J) :
    around a q p i ≤ value (up a i) (atBit q i true) p := by
  have sub : (zeros q).filter (fun A => i ∉ A) ⊆ zeros (atBit q i true) := by
    intro A h
    obtain ⟨z,t⟩ := mem_filter.mp h
    exact mem_zeros.mpr (negative_right (mem_zeros.mp z) t)
  refine le_trans ?_ (sum_le_sum_of_subset (f := fun N => amount p N * up a i N) sub)
  apply le_of_eq
  refine sum_congr rfl fun N h => ?_
  simp [up,(mem_filter.mp h).2]

theorem through_bound (a : Finset J → ℕ) (q : Fb J) (p : J → ℕ) (i : J) :
    through a q p i ≤ value (down a i) (atBit q i false) p := by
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
  have b := sum_le_sum_of_subset (f := fun N => amount p N * down a i N) sub
  rw [sum_image inj] at b
  refine le_trans (le_of_eq ?_) b
  refine sum_congr rfl fun N h => ?_
  simp [del,down,insert_erase (mem_filter.mp h).2]

theorem through_forced (a : Finset J → ℕ) (p : J → ℕ)
    (e : atBit q i false = Crown.flat false) :
    through a q p i ≤ a {i} := by
  have u := through_bound a q p i
  rw [e] at u
  have sub : zeros (Crown.flat false : Fb J) ⊆ {∅} := by
    intro C h
    apply mem_singleton.mpr
    ext j
    simp
    intro hj
    have := (mem_zeros.mp h).2 j hj
    contradiction
  refine u.trans (le_trans (sum_le_sum_of_subset sub) ?_)
  have z : amount p ∅ = 1 := prod_empty
  simp [z,down]

end Direct.Toll
