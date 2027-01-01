import Direct.RepeatSampleProduct
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Concentration on the finite space of all ordered samples

A sample is a function from the set of observation indices to the
population. Counting every function equally gives independent uniform
observations with replacement. Each centered factor averages to one,
so its product also averages to one. Testing both signs and taking a
union bound gives a simultaneous estimate without any independence
assumption between the statistics.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Repetition.Sample

variable {Ω J T : Type} [Fintype Ω] [Fintype J] {η : ℚ} {M : ℕ}

def mean (g : Ω → ℚ) : ℚ := (∑ x, g x) / Fintype.card Ω

theorem mean_neg (g : Ω → ℚ) : mean (fun x => -g x) = -mean g := by
  rw [mean, mean, sum_neg_distrib, neg_div]

variable [Nonempty Ω]

theorem centered_sum (g : Ω → ℚ) : ∑ x, (g x - mean g) = 0 := by
  have pos : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, mean,
    mul_div_cancel₀ _ pos.ne', sub_self]

theorem centered_bound (g : Ω → ℚ) (small : ∀ x, |g x| ≤ 2) (x : Ω) :
    |g x - mean g| ≤ 4 := by
  have pos : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have avg : |mean g| ≤ 2 := by
    rw [mean, abs_div, abs_of_pos pos, div_le_iff₀ pos]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => small y).trans ?_)
    rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]
  linarith only [abs_sub (g x) (mean g), small x, avg]

def weight (η : ℚ) (g : Ω → ℚ) (Q : J → Ω) : ℚ :=
  ∏ j, (1 + η / 32 * (g (Q j) - mean g))

/-- The sum factors exactly into one copy of the population size per draw. -/
theorem weight_total (J : Type) [DecidableEq J] [Fintype J] (η : ℚ) (g : Ω → ℚ) :
    (∑ Q : J → Ω, weight η g Q) = (Fintype.card (J → Ω) : ℚ) := by
  have factor : (∑ x, (1 + η / 32 * (g x - mean g))) = (Fintype.card Ω : ℚ) := by
    rw [sum_add_distrib, ← mul_sum, centered_sum, mul_zero, add_zero,
      sum_const, nsmul_eq_mul, card_univ, mul_one]
  have expand := Fintype.prod_sum (κ := fun _ : J => Ω)
    (fun _ x => 1 + η / 32 * (g x - mean g))
  simpa only [weight, factor, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow] using
    expand.symm

theorem weight_nonneg (g : Ω → ℚ) (Q : J → Ω) (small : ∀ x, |g x| ≤ 2)
    (pos : 0 ≤ η) (unit : η ≤ 1) : 0 ≤ weight η g Q :=
  prod_nonneg fun j _ => factor_nonneg pos unit (centered_bound g small (Q j))

variable [Nonempty J]

theorem weight_large (g : Ω → ℚ) (Q : J → Ω) (small : ∀ x, |g x| ≤ 2)
    (pos : 0 ≤ η) (unit : η ≤ 1) (high : η ≤ mean (g ∘ Q) - mean g) :
    (1 + η^2/64)^Fintype.card J ≤ weight η g Q := by
  have den : (0 : ℚ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  apply product_deviation (fun j => g (Q j) - mean g) pos unit
    (fun j => centered_bound g small (Q j))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
  have up := (le_div_iff₀ den).mp (le_sub_iff_add_le.mp high)
  simp only [Function.comp_apply] at up
  linarith only [up]

/-- Count violations of a two-sided additive estimate. M is a lower
bound for the weight in at least one of the two directions on failure. -/
theorem bad_count (J : Type) [DecidableEq J] [Fintype J] [Nonempty J] (g : Ω → ℚ)
    (small : ∀ x, |g x| ≤ 2) (pos : 0 ≤ η) (unit : η ≤ 1)
    (growth : (M : ℚ) ≤ (1 + η^2/64)^Fintype.card J) :
    M * (univ.filter fun Q : J → Ω => ¬ |mean (g ∘ Q) - mean g| ≤ η).card ≤
      2 * Fintype.card (J → Ω) := by
  let neg := fun x => -g x
  let B := univ.filter fun Q : J → Ω => ¬ |mean (g ∘ Q) - mean g| ≤ η
  let W (Q : J → Ω) := weight η g Q + weight η neg Q
  have small' (x : Ω) : |neg x| ≤ 2 := by simpa [neg] using small x
  have nn (Q : J → Ω) : 0 ≤ W Q :=
    add_nonneg (weight_nonneg g Q small pos unit) (weight_nonneg neg Q small' pos unit)
  have lower (Q : J → Ω) (mem : Q ∈ B) : (M : ℚ) ≤ W Q := by
    have fail := (mem_filter.mp mem).2
    by_cases high : η ≤ mean (g ∘ Q) - mean g
    · exact (growth.trans (weight_large g Q small pos unit high)).trans
        (le_add_of_nonneg_right (weight_nonneg neg Q small' pos unit))
    have low : η ≤ mean (neg ∘ Q) - mean neg := by
      change η ≤ mean (fun j => -(g ∘ Q) j) - mean (fun x => -g x)
      rw [mean_neg, mean_neg]
      have lower := mt abs_le.mpr fail
      have lt : mean (g ∘ Q) - mean g < -η :=
        lt_of_not_ge fun h => lower ⟨h, (not_le.mp high).le⟩
      linarith only [lt]
    exact (growth.trans (weight_large neg Q small' pos unit low)).trans
      (le_add_of_nonneg_left (weight_nonneg g Q small pos unit))
  change M * B.card ≤ 2 * Fintype.card (J → Ω)
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = ∑ _Q ∈ B, (M : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ Q ∈ B, W Q := sum_le_sum lower
    _ ≤ ∑ Q, W Q := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Q _ _ => nn Q
    _ = _ := by
      unfold W
      rw [sum_add_distrib, weight_total, weight_total, two_mul]

/-- A finite collection of statistics on one sample. A sixfold margin
over the number of statistics suffices for success on two thirds of
the ordered samples. -/
theorem simultaneous_finite [DecidableEq J] [Fintype T] (g : T → Ω → ℚ) (good : (J → Ω) → Prop)
    [DecidablePred good] (small : ∀ t x, |g t x| ≤ 2) (pos : 0 ≤ η) (unit : η ≤ 1)
    (growth : (M : ℚ) ≤ (1 + η^2/64)^Fintype.card J) (nonzero : 0 < M)
    (margin : 6 * Fintype.card T ≤ M)
    (sufficient : ∀ Q, (∀ t, |mean (g t ∘ Q) - mean (g t)| ≤ η) → good Q) :
    2 * Fintype.card (J → Ω) ≤ 3 * (univ.filter good).card := by
  let B := univ.filter fun Q => ¬ good Q
  let fail (t : T) := univ.filter fun Q : J → Ω => ¬ |mean (g t ∘ Q) - mean (g t)| ≤ η
  have cover : B ⊆ univ.biUnion fail := by
    intro Q h
    have miss := mt (sufficient Q) (mem_filter.mp h).2
    push_neg at miss
    obtain ⟨t, ht⟩ := miss
    exact mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨mem_univ _, not_le.mpr ht⟩⟩
  have total : M * B.card ≤ Fintype.card T * (2 * Fintype.card (J → Ω)) := by
    calc
      _ ≤ M * ∑ t, (fail t).card :=
        Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ = ∑ t, M * (fail t).card := mul_sum _ _ _
      _ ≤ ∑ _t : T, 2 * Fintype.card (J → Ω) :=
        sum_le_sum fun t _ => bad_count J (g t) (small t) pos unit growth
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  have bad : 3 * B.card ≤ Fintype.card (J → Ω) := by
    apply Nat.le_of_mul_le_mul_left _ nonzero
    calc
      M * (3 * B.card) = 3 * (M * B.card) := by ring
      _ ≤ 3 * (Fintype.card T * (2 * Fintype.card (J → Ω))) := Nat.mul_le_mul_left _ total
      _ = (6 * Fintype.card T) * Fintype.card (J → Ω) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ margin
  have partition : (univ.filter good).card + B.card = Fintype.card (J → Ω) := by
    rw [← card_univ]
    exact filter_card_add_filter_neg_card_eq_card good
  omega

end Direct.Repetition.Sample
