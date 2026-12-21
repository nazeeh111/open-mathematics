import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination

/-!
The minimal-excess argument for the cubic coefficient in the
ten-unit case. A polynomial modulo fifth powers is its coefficient
table, extended by zero outside the exponent box.
-/
namespace AJT.Cubic
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R]

def raiseAt (m : ι → Nat) (i j : ι) : Nat :=
  m j + if j = i then 1 else 0

def excess (m : ι → Nat) := ∑ j, (m j - 2)

def heavy (m : ι → Nat) := univ.filter fun j => 2 ≤ m j

def directional (a : (ι → Nat) → R) (v : ι → R) (m : ι → Nat) :=
  ∑ i, v i * (↑(m i + 1) : R) * a (raiseAt m i)

omit [DecidableEq ι] in
/-- At most two coordinates of a degree-seven candidate can have
exponent at least two when the excess is at least two. -/
theorem heavy_bound (m : ι → Nat) (deg : (∑ j, m j) ≤ 7) (bad : 2 ≤ excess m) :
    (heavy m).card ≤ 2 := by
  have e : ∑ j, (if 2 ≤ m j then 2 else 0 : Nat) = (heavy m).card * 2 := by
    rw [← sum_filter]
    simp [heavy]
  have h : (heavy m).card * 2 + excess m ≤ ∑ j, m j := by
    rw [← e, excess, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split <;> omega
  omega

theorem decrease (m : ι → Nat) (i j : ι) (hi : 3 ≤ m i) (hj : m j < 2) :
    excess (raiseAt (fun k => m k - if k = i then 1 else 0) j) < excess m := by
  have hne : i ≠ j := by intro h; subst j; omega
  unfold excess
  apply sum_lt_sum
  · intro k _
    unfold raiseAt
    by_cases h : k = i
    · subst k; simp [hne]; omega
    by_cases h' : k = j
    · subst k; simp [h]; omega
    simp [h,h']
  · refine ⟨i,mem_univ _,?_⟩
    simp [raiseAt,hne]; omega

/-- Any nonzero table as above, annihilated along directions projecting
onto every pair, has an exponent pattern of excess at most one. -/
theorem low_excess (h5 : (5 : R) = 0) (a : (ι → Nat) → R)
    (degree : ∀ m, a m ≠ 0 → (∑ j, m j) ≤ 7)
    (box : ∀ m, a m ≠ 0 → ∀ i, m i ≤ 4)
    (dirs : ∀ (T : Finset ι) (i : ι), i ∈ T → T.card ≤ 2 →
      ∃ v : ι → R, v i = 1 ∧ (∀ j ∈ T, j ≠ i → v j = 0) ∧ ∀ m, directional a v m = 0)
    (nz : ∃ m, a m ≠ 0) :
    ∃ m, a m ≠ 0 ∧ excess m ≤ 1 := by
  classical
  have choose : ∃ n, ∃ m, a m ≠ 0 ∧ excess m = n := by
    obtain ⟨m,h⟩ := nz
    exact ⟨_,m,h,rfl⟩
  obtain ⟨m,hm,em⟩ := Nat.find_spec choose
  refine ⟨m,hm,?_⟩
  by_contra! hx
  have high : ∃ i, 3 ≤ m i := by
    by_contra! h
    have empty : excess m = 0 := by
      exact sum_eq_zero fun j _ => Nat.sub_eq_zero_of_le (by have := h j; omega)
    omega
  obtain ⟨i,hi⟩ := high
  have iT : i ∈ heavy m := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨v,vi,hv,hd⟩ := dirs (heavy m) i iT (heavy_bound m (degree m hm) hx)
  let b := fun k => m k - if k = i then 1 else 0
  have up : raiseAt b i = m := by
    funext k
    by_cases h : k = i
    · subst k; simp [raiseAt,b]; omega
    simp [raiseAt,b,h]
  have small (j : ι) (hj : m j < 2) : a (raiseAt b j) = 0 := by
    by_contra h
    have lb := Nat.find_min' choose (show ∃ m, a m ≠ 0 ∧ excess m = excess (raiseAt b j)
      from ⟨_,h,rfl⟩)
    exact not_le.mpr (decrease m i j hi hj) (em.le.trans lb)
  specialize hd b
  unfold directional at hd
  rw [sum_eq_single_of_mem i (mem_univ i)] at hd
  · have bi : b i + 1 = m i := by simp [b]; omega
    rw [vi,one_mul,up,bi] at hd
    apply hm
    have bound := box m hm i
    have h : m i = 3 ∨ m i = 4 := by omega
    rcases h with h | h
    · rw [h] at hd
      norm_num at hd
      linear_combination 2*hd - a m*h5
    · rw [h] at hd
      norm_num at hd
      linear_combination a m*h5 - hd
  · intro j _ hji
    by_cases h : 2 ≤ m j
    · rw [hv j (mem_filter.mpr ⟨mem_univ _,h⟩) hji,zero_mul,zero_mul]
    rw [small j (by omega), mul_zero]

#print axioms heavy_bound
#print axioms decrease
#print axioms low_excess
end AJT.Cubic
