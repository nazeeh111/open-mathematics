import Direct.RepeatLaws
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Subset laws and their one-coordinate recurrences

All three sampling laws are products with fixed odds of including each
coordinate. Splitting a powerset by its last coordinate gives the same
recurrence for each. To force inclusion of a set, restrict the fair law
to supersets and compensate for the probability of the forced bits.
-/

open Finset
noncomputable section
namespace Direct.Repetition.Lists
namespace Sampling

variable {I : Type} [DecidableEq I]

/-- Include each element of `s` independently with odds `b` to one. -/
def weight (b : ℝ) (s x : Finset I) : ℝ :=
  if x ⊆ s then b ^ x.card / (1 + b) ^ s.card else 0

theorem fair_eq : @fair I _ = weight 1 := by
  funext s x
  norm_num [fair, weight]

theorem keep_eq : @keep I _ = weight 3 := by
  funext s x
  norm_num [keep, weight]

theorem thin_eq : @thin I _ = weight 2 := by
  funext s x
  norm_num [thin, weight]

theorem weight_pos (b : ℝ) (hb : 0 < b) (s x : Finset I) :
    0 < weight b s x ↔ x ⊆ s := by
  unfold weight
  split
  · rename_i hx
    exact iff_of_true (div_pos (pow_pos hb _) (pow_pos (add_pos zero_lt_one hb) _)) hx
  · rename_i hx
    exact iff_of_false (lt_irrefl _) hx

theorem weight_nonneg (b : ℝ) (hb : 0 < b) (s x : Finset I) :
    0 ≤ weight b s x := by
  by_cases hx : x ⊆ s
  · exact ((weight_pos b hb s x).mpr hx).le
  · simp [weight, hx]

theorem fill_nonneg (s x y : Finset I) : 0 ≤ fill s x y := by
  unfold fill
  split
  · exact (div_pos (pow_pos zero_lt_two _) (pow_pos zero_lt_two _)).le
  · exact le_rfl

/-- Factor the joint probability by sampling the larger subset first. -/
theorem joint (s x y : Finset I) :
    fair s x * fill s x y = keep s y * thin y x := by
  by_cases hxy : x ⊆ y
  · by_cases hy : y ⊆ s
    · rw [fair, if_pos (hxy.trans hy), fill, if_pos ⟨hxy, hy⟩, keep, if_pos hy,
        thin, if_pos hxy, div_mul_div_comm, one_mul, ← mul_pow,
        show (2 : ℝ) * 2 = 4 by norm_num, div_mul_div_comm, mul_comm ((4 : ℝ) ^ s.card),
        mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))]
    · simp [fill, keep, hy]
  · simp [fill, thin, hxy]

variable [Fintype I]

theorem weight_powerset (b : ℝ) (s : Finset I) (g : Finset I → ℝ) :
    (∑ x, weight b s x * g x) = (∑ x ∈ s.powerset, b ^ x.card * g x) / (1 + b) ^ s.card := by
  calc
    _ = ∑ x ∈ s.powerset, weight b s x * g x := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro x _ hx
      simp [weight, mt mem_powerset.mpr hx]
    _ = _ := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [weight, if_pos (mem_powerset.mp hx), div_mul_eq_mul_div, div_eq_mul_inv]

theorem weight_insert (b : ℝ) (s : Finset I) (i : I) (hi : i ∉ s) (g : Finset I → ℝ) :
    (∑ x, weight b (insert i s) x * g x) =
      ((∑ x, weight b s x * g x) + b * ∑ x, weight b s x * g (insert i x)) / (1 + b) := by
  rw [weight_powerset, weight_powerset, weight_powerset, sum_powerset_insert hi,
    card_insert_of_not_mem hi, pow_succ]
  have upper : (∑ x ∈ s.powerset, b ^ (insert i x).card * g (insert i x)) =
      b * ∑ x ∈ s.powerset, b ^ x.card * g (insert i x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [card_insert_of_not_mem (not_mem_mono (mem_powerset.mp hx) hi), pow_succ', mul_assoc]
  rw [upper, ← div_div, add_div, mul_div_assoc b]

theorem weight_sum (b : ℝ) (hb : 0 < b) (s : Finset I) : ∑ x, weight b s x = 1 := by
  induction s using Finset.induction_on with
  | empty => simpa using weight_powerset b (∅ : Finset I) (fun _ => 1)
  | @insert i s hi ih =>
    simpa only [mul_one, ih, div_self (add_pos zero_lt_one hb).ne'] using
      weight_insert b s i hi (fun _ => 1)

theorem fair_insert (s : Finset I) (i : I) (hi : i ∉ s) (g : Finset I → ℝ) :
    (∑ x, fair (insert i s) x * g x) =
      ((∑ x, fair s x * g x) + ∑ x, fair s x * g (insert i x)) / 2 := by
  rw [fair_eq]
  simpa only [one_mul, one_add_one_eq_two] using weight_insert 1 s i hi g

theorem keep_insert (s : Finset I) (i : I) (hi : i ∉ s) (g : Finset I → ℝ) :
    (∑ x, keep (insert i s) x * g x) =
      ((∑ x, keep s x * g x) + 3 * ∑ x, keep s x * g (insert i x)) / 4 := by
  rw [keep_eq]
  simpa only [show (1 : ℝ) + 3 = 4 by norm_num] using weight_insert 3 s i hi g

theorem above_pos (s x : Finset I) (hx : x ⊆ s) (g : Finset I → ℝ)
    (hg : ∀ y, y ⊆ s → 0 < g y) : 0 < above s x g := by
  unfold above
  refine sum_pos' ?_ ⟨x, mem_univ x, mul_pos ?_ (hg x hx)⟩
  · intro y _
    by_cases hy : y ⊆ s
    · exact mul_nonneg (fill_nonneg s x y) (hg y hy).le
    · simp [fill, hy]
  · rw [fill, if_pos ⟨Subset.rfl, hx⟩]
    exact div_pos (pow_pos zero_lt_two _) (pow_pos zero_lt_two _)

/-- The conditional average is a fair average restricted to supersets. -/
theorem above_eq (s x : Finset I) (g : Finset I → ℝ) :
    above s x g = ∑ y, fair s y * (if x ⊆ y then (2 : ℝ) ^ x.card * g y else 0) := by
  unfold above
  refine sum_congr rfl fun y _ => ?_
  by_cases hxy : x ⊆ y
  · by_cases hy : y ⊆ s
    · simp only [fill, fair, hxy, hy, and_self, if_true, div_mul_eq_mul_div, one_mul]
    · simp [fill, fair, hy]
  · simp [fill, hxy]

theorem fill_lo (s x : Finset I) (hx : x ⊆ s) (i : I) (hi : i ∉ s) (g : Finset I → ℝ) :
    above (insert i s) x g =
      (above s x g + above s x (fun y => g (insert i y))) / 2 := by
  rw [above_eq, fair_insert s i hi, above_eq, above_eq]
  simp only [subset_insert_iff_of_not_mem (not_mem_mono hx hi)]

theorem fill_hi (s x : Finset I) (hx : x ⊆ s) (i : I) (hi : i ∉ s) (g : Finset I → ℝ) :
    above (insert i s) (insert i x) g = above s x (fun y => g (insert i y)) := by
  rw [above_eq, fair_insert s i hi, above_eq]
  have lower : (∑ y, fair s y *
      (if insert i x ⊆ y then (2 : ℝ) ^ (insert i x).card * g y else 0)) = 0 := by
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : y ⊆ s
    · simp [insert_subset_iff, not_mem_mono hy hi]
    · simp [fair, hy]
  rw [lower, zero_add, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have hix := not_mem_mono hx hi
  simp only [insert_subset_insert_iff hix, card_insert_of_not_mem hix, pow_succ]
  split <;> ring

end Sampling

open Sampling

/-- The sampling laws on an arbitrary finite ground set. -/
theorem measure_laws (I : Type) [DecidableEq I] [Fintype I] : Laws I where
  fair_nonneg s x := by rw [fair_eq]; exact weight_nonneg 1 zero_lt_one s x
  fair_pos s x := by rw [fair_eq]; exact weight_pos 1 zero_lt_one s x
  fair_sum s := by rw [fair_eq]; exact weight_sum 1 zero_lt_one s
  keep_nonneg s y := by rw [keep_eq]; exact weight_nonneg 3 (by norm_num) s y
  keep_pos s y := by rw [keep_eq]; exact weight_pos 3 (by norm_num) s y
  keep_sum s := by rw [keep_eq]; exact weight_sum 3 (by norm_num) s
  thin_nonneg y x := by rw [thin_eq]; exact weight_nonneg 2 zero_lt_two y x
  thin_sum y := by rw [thin_eq]; exact weight_sum 2 zero_lt_two y
  fill_nonneg := Sampling.fill_nonneg
  joint := Sampling.joint
  above_pos := Sampling.above_pos
  keep_insert := Sampling.keep_insert
  fair_insert := Sampling.fair_insert
  fill_lo := Sampling.fill_lo
  fill_hi := Sampling.fill_hi

end Direct.Repetition.Lists
