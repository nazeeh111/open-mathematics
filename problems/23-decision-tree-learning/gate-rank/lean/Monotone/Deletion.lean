import Monotone.Localization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The arithmetic step after factoring the probability generating polynomial.
The factors, the cap, and the resulting power bound are explicit. -/
namespace CubeTree.Deletion
open Finset

variable {I : Type} [DecidableEq I]

theorem product_bound (s : Finset I) (x : I → ℚ) (a : ℚ)
    (ha : 0 ≤ a) (hx : ∀ i ∈ s, 0 ≤ x i)
    (av : ∑ i ∈ s, x i ≤ (s.card:ℚ)*a) :
    ∏ i ∈ s, x i ≤ a^s.card := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases all : ∀ i ∈ s, x i ≤ a
    · simpa using (Finset.prod_le_prod hx all)
    push_neg at all
    obtain ⟨j,hj,big⟩ := all
    obtain ⟨i,hi,small⟩ : ∃ i ∈ s, x i < a := by
      by_contra! h
      have up := Finset.sum_lt_sum h ⟨j,hj,big⟩
      simp only [sum_const, nsmul_eq_mul] at up
      exact (not_lt_of_ge av) up
    have ne : j ≠ i := fun e => by rw [e] at big; exact (not_lt_of_ge small.le) big
    let t := s.erase i
    have jt : j ∈ t := mem_erase.mpr ⟨ne,hj⟩
    let y := fun k => x k + (if j = k then x i - a else 0)
    have nn : ∀ k ∈ t, 0 ≤ y k := by
      intro k hk
      obtain ⟨_,ks⟩ := mem_erase.mp hk
      dsimp [y]
      split
      next he => rw [← he]; linarith [hx i hi]
      next => simpa using hx k ks
    have card : t.card + 1 = s.card := card_erase_add_one hi
    have cQ : (t.card:ℚ) + 1 = s.card := by exact_mod_cast card
    have avg : ∑ k ∈ t, y k ≤ (t.card:ℚ)*a := by
      have ex : ∑ k ∈ t, x k + x i = ∑ k ∈ s, x k := sum_erase_add _ _ hi
      simp only [y,sum_add_distrib,sum_ite_eq,jt,if_true]
      rw [← cQ] at av
      linarith
    have bound := ih t (erase_ssubset hi) y nn avg
    have same : ∏ k ∈ t.erase j, x k = ∏ k ∈ t.erase j, y k :=
      prod_congr rfl fun k hk => by simp [y, Ne.symm (mem_erase.mp hk).1]
    have inc : x j*x i ≤ y j*a := by
      simp only [y, if_true]
      nlinarith
    have sign : 0 ≤ ∏ k ∈ t.erase j, x k :=
      prod_nonneg fun k hk => hx k (mem_of_mem_erase (mem_of_mem_erase hk))
    calc
      _ = (∏ k ∈ t, x k) * x i := (prod_erase_mul _ _ hi).symm
      _ ≤ (∏ k ∈ t, y k) * a := by
        rw [← prod_erase_mul _ x jt, ← prod_erase_mul _ y jt, mul_assoc, mul_assoc,
          ← same]
        exact mul_le_mul_of_nonneg_left inc sign
      _ ≤ a^t.card * a := mul_le_mul_of_nonneg_right bound ha
      _ = _ := by rw [← pow_succ, card]

theorem avoid (s : Finset I) (q : I → ℚ) (p : ℚ)
    (hp : p ≤ 1) (hq : ∀ i ∈ s, q i ≤ 1)
    (kills : (s.card : ℚ)*p ≤ ∑ i ∈ s, q i) :
    (∏ i ∈ s, (1-q i)) ≤ (1-p)^s.card := by
  apply product_bound s (fun i => 1-q i) (1-p) (sub_nonneg.mpr hp)
    (fun i hi => sub_nonneg.mpr (hq i hi))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

end CubeTree.Deletion
