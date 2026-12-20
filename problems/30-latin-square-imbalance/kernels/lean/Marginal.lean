import Balance
import Mathlib.Tactic.LinearCombination

/-!
# Algebra of the simultaneous row and column correction

This checks the equations at one threshold. The existence and uniform
bounds for the potentials are separate analytic questions.
-/
namespace Balance.Kernels
open Finset
variable {I C R : Type*} [Fintype I] [Fintype C] [CommRing R]

def repaired (F K : I → C → R) (a : I → R) (b : C → R) (i : I) (j : C) : R :=
  F i j - K i j * (a i + b j)

omit [Fintype I] in
theorem row_marginal (F K : I → C → R) (a : I → R) (b : C → R) (i : I) (t : R)
    (h : (∑ j, K i j)*a i + ∑ j, K i j*b j = (∑ j, F i j) - t) :
    ∑ j, repaired F K a b i j = t := by
  simp only [repaired, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul]
  rw [h]
  ring

omit [Fintype C] in
theorem column_marginal (F K : I → C → R) (a : I → R) (b : C → R) (j : C) (t : R)
    (h : (∑ i, K i j*a i) + (∑ i, K i j)*b j = (∑ i, F i j) - t) :
    ∑ i, repaired F K a b i j = t := by
  simp only [repaired, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul]
  rw [h]
  ring

theorem compatible (F : I → C → R) (x y : R)
    (h : Fintype.card I • x = Fintype.card C • y) :
    ∑ i, ((∑ j, F i j)-x) = ∑ j, ((∑ i, F i j)-y) := by
  rw [sum_sub_distrib, sum_sub_distrib, sum_comm (f := F)]
  simp only [sum_const, card_univ, h]

omit [Fintype I] [Fintype C] in
theorem gauge (F K : I → C → R) (a : I → R) (b : C → R) (t : R) (i : I) (j : C) :
    repaired F K (fun i => a i + t) (fun j => b j - t) i j =
      repaired F K a b i j := by
  unfold repaired
  ring

theorem quadratic_form (K : I → C → R) (a : I → R) (b : C → R) :
    (∑ i, a i * ((∑ j, K i j)*a i + ∑ j, K i j*b j)) +
    (∑ j, b j * ((∑ i, K i j*a i) + (∑ i, K i j)*b j)) =
      ∑ i, ∑ j, K i j * (a i + b j)^2 := by
  simp only [sum_mul, ← sum_add_distrib, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f :=
    fun j i => b j * (K i j * a i + K i j * b j)), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

omit [Fintype I] [Fintype C] in
theorem tied (F K : I → C → R) (a : I → R) (b : C → R) (i t : I)
    (hf : F i = F t) (hk : K i = K t)
    (ha : a i = a t) :
    repaired F K a b i = repaired F K a b t := by
  funext j
  simp only [repaired, hf, hk, ha]

theorem equal_shift (x u : ℤ) : |(x+u)-(x+u)| = 0 := by simp

theorem away_from_ties (x y u v r : ℤ)
    (hu : |u| ≤ r) (hv : |v| ≤ r) (hg : 2*r < |x-y|) :
    |(x+u)-(y+v)| - |x-y| = if x < y then v-u else u-v := by
  simp only [abs_le] at hu hv
  by_cases h : x < y
  · rw [if_pos h, abs_of_neg (show x-y < 0 by omega)] at *
    rw [abs_of_neg (by omega : (x+u)-(y+v)<0)]
    ring
  · have : 0 ≤ x-y := by omega
    rw [abs_of_nonneg this] at hg
    rw [if_neg h, abs_of_nonneg this, abs_of_nonneg (by omega : 0 ≤ (x+u)-(y+v))]
    ring

theorem close_pair_bound (x y u v r e : ℤ)
    (hu : |u| ≤ r) (hv : |v| ≤ r) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    abs (|(x+u)-(y+v)| - |x-y| - e*(u-v)) ≤ 4*r := by
  simp only [abs_le] at hu hv
  have gap : -2*r ≤ |(x+u)-(y+v)| - |x-y| ∧ |(x+u)-(y+v)| - |x-y| ≤ 2*r := by
    by_cases h : (x+u)-(y+v) < 0
    · rw [abs_of_neg h]
      by_cases hx : x-y < 0
      · rw [abs_of_neg hx]; omega
      · rw [abs_of_nonneg (show 0 ≤ x-y by omega)]; omega
    · rw [abs_of_nonneg (show 0 ≤ (x+u)-(y+v) by omega)]
      by_cases hx : x-y < 0
      · rw [abs_of_neg hx]; omega
      · rw [abs_of_nonneg (show 0 ≤ x-y by omega)]; omega
  rw [abs_le]
  rcases he with rfl|rfl|rfl <;> norm_num <;> omega

end Balance.Kernels
