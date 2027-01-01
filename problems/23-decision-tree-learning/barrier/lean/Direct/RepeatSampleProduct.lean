import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A rational product test for deviations of a sample mean

We prove the needed arithmetic-geometric mean bound directly over the
rationals. For centered observations y of magnitude at most four, the
factors 1 + η y / 32 are nonnegative. If the mean of y reaches η,
the product of the factors grows by at least (1 + η²/64) per observation
in geometric mean. This conclusion is deterministic.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Repetition.Sample

variable {J : Type}

/-- If a factor exceeds c, another is below c. Transfer the excess
to the smaller one. The first factor becomes c, and the product does
not decrease. Remove that factor and induct on the remaining set. -/
theorem product_bound (s : Finset J) (c : ℚ) (hc : 0 ≤ c) (g : J → ℚ)
    (nn : ∀ j ∈ s, 0 ≤ g j) (total : (∑ j ∈ s, g j) ≤ s.card * c) :
    (∏ j ∈ s, g j) ≤ c^s.card := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    by_cases small : ∀ j ∈ s, g j ≤ c
    · rw [← prod_const]
      exact prod_le_prod nn small
    push_neg at small
    obtain ⟨i, hi, gt⟩ := small
    obtain ⟨j, hj, lt⟩ : ∃ j ∈ s, g j < c := by
      by_contra! ge
      have strict : (∑ _j ∈ s, c) < ∑ k ∈ s, g k :=
        sum_lt_sum ge ⟨i, hi, gt⟩
      rw [sum_const, nsmul_eq_mul] at strict
      exact (not_lt_of_ge total) strict
    have ne : j ≠ i := by rintro rfl; exact (not_lt_of_ge gt.le) lt
    have hji : j ∈ s.erase i := mem_erase.mpr ⟨ne, hj⟩
    let w := Function.update g j (g i + g j - c)
    have atj : w j = g i + g j - c := Function.update_self _ _ _
    have off (k : J) (hk : k ∈ (s.erase i).erase j) : w k = g k :=
      Function.update_of_ne (mem_erase.mp hk).1 _ _
    have count : s.card = (s.erase i).card + 1 := by
      rw [card_erase_of_mem hi]
      have pos := card_pos.mpr ⟨i, hi⟩
      omega
    have nonneg : ∀ k ∈ s.erase i, 0 ≤ w k := by
      intro k hk
      by_cases eq : k = j
      · rw [eq, atj]
        linarith only [gt, nn j hj]
      rw [off k (mem_erase.mpr ⟨eq, hk⟩)]
      exact nn k (mem_erase.mp hk).2
    have budget : (∑ k ∈ s.erase i, w k) ≤ (s.erase i).card * c := by
      rw [← sum_erase_add _ w hji, sum_congr rfl off, atj]
      rw [← sum_erase_add _ g hi, ← sum_erase_add _ g hji, count,
        Nat.cast_add, Nat.cast_one] at total
      linarith only [total]
    have pair : g j * g i ≤ w j * c := by
      rw [atj]
      linarith only [mul_nonneg (sub_nonneg.mpr gt.le) (sub_nonneg.mpr lt.le)]
    calc
      _ ≤ (∏ k ∈ s.erase i, w k) * c := by
        rw [← prod_erase_mul _ g hi, ← prod_erase_mul _ g hji,
          ← prod_erase_mul _ w hji, prod_congr rfl off, mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left pair (prod_nonneg ?_)
        exact fun k hk => nn k (mem_erase.mp (mem_erase.mp hk).2).2
      _ ≤ c^(s.erase i).card * c :=
        mul_le_mul_of_nonneg_right (ih _ (erase_ssubset hi) w nonneg budget) hc
      _ = _ := by rw [count, pow_succ]

variable {η y : ℚ}

theorem factor_nonneg (pos : 0 ≤ η) (unit : η ≤ 1) (small : |y| ≤ 4) :
    0 ≤ 1 + η / 32 * y := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp small).1 pos
  linarith only [h, unit]

/-- Multiply a forward factor and a backward factor. The loss is
quadratic in η, uniformly over the entire range of observations. -/
theorem factor_pair (η : ℚ) (small : |y| ≤ 4) :
    (1 + η^2/64) * (1 - η^2/32) ≤ (1 + η/32*y) * (1 - η/32*y) := by
  obtain ⟨lo, hi⟩ := abs_le.mp small
  have square : 0 ≤ 16 - y^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  linarith only [mul_nonneg (sq_nonneg η) square, sq_nonneg (η^2)]

/-- The backward factors average at most 1 - η²/32. Their product
therefore supplies the upper bound needed to isolate the forward ones. -/
theorem product_deviation [Fintype J] (y : J → ℚ)
    (pos : 0 ≤ η) (unit : η ≤ 1) (small : ∀ j, |y j| ≤ 4)
    (large : Fintype.card J * η ≤ ∑ j, y j) :
    (1 + η^2/64)^Fintype.card J ≤ ∏ j, (1 + η/32*y j) := by
  have c : 0 < 1 - η^2/32 := by
    linarith only [pow_le_pow_left₀ pos unit 2]
  have d : 0 ≤ 1 + η^2/64 := by linarith only [sq_nonneg η]
  have back (j : J) : 0 ≤ 1 - η/32*y j := by
    simpa [sub_eq_add_neg] using
      (factor_nonneg pos unit (y := -y j) (by simpa using small j))
  have sums : (∑ j, (1 - η/32*y j)) ≤ Fintype.card J * (1 - η^2/32) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left large pos]
  have upper : (∏ j, (1 - η/32*y j)) ≤ (1 - η^2/32)^Fintype.card J := by
    apply product_bound _ _ c.le _ (fun j _ => back j)
    rwa [card_univ]
  apply le_of_mul_le_mul_right _ (pow_pos c (Fintype.card J))
  calc
    _ = ∏ _j : J, (1 + η^2/64) * (1 - η^2/32) := by
      rw [prod_const, card_univ, mul_pow]
    _ ≤ ∏ j, (1 + η/32*y j) * (1 - η/32*y j) :=
      prod_le_prod (fun _ _ => mul_nonneg d c.le) (fun j _ => factor_pair η (small j))
    _ ≤ _ := by
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left upper
        (prod_nonneg fun j _ => factor_nonneg pos unit (small j))

end Direct.Repetition.Sample
