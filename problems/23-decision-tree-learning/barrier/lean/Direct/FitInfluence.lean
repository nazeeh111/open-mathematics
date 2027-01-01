import Direct.FitPruneBase

/-!
# Total influence relative to the minority probability

Every changing edge has exactly one endpoint where a fixed constant
is wrong. At such a word each sensitive coordinate must be tested.
The exponential moment of the number of distinct tests is at most the
leaf count, even with repeated queries. Applying a linear lower bound
at h + 1 gives the additive error of one leaf count divided by 2^h.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fit
open Repetition Repetition.Cut Repetition.Pivot Repetition.Prune

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Each changing edge contributes two words to the pivotal set and
one word to the portion on which the constant c is wrong. -/
private theorem pivot_pair (f : Input I → Bool) (c : Bool) (i : I) :
    (pivots f i).card =
      2 * ∑ x ∈ univ.filter (fun x => f x ≠ c), if x ∈ pivots f i then 1 else 0 := by
  have live (x : Input I) : x ∈ pivots f i ↔ f x ≠ f (Filter.flip i x) := by
    have here : endpoint i (x i) x = x := by
      funext j
      by_cases e : j = i <;> simp [endpoint, e]
    have there : endpoint i (!(x i)) x = Filter.flip i x := by
      funext j
      by_cases e : j = i <;> simp [endpoint, Filter.flip, e]
    cases bit : x i <;> simp [bit] at here there <;> simp [pivots, here, there, ne_comm]
  let hit (x : Input I) : ℕ := if f x ≠ c then (if x ∈ pivots f i then 1 else 0) else 0
  have pair (x : Input I) :
      hit x + hit (Filter.flip i x) = if x ∈ pivots f i then 1 else 0 := by
    have undo : Filter.flip i (Filter.flip i x) = x := (Filter.flip i).left_inv x
    simp only [hit, live, undo]
    cases c <;> cases f x <;> cases f (Filter.flip i x) <;> decide
  calc
    _ = ∑ x, if x ∈ pivots f i then (1 : ℕ) else 0 := by simp
    _ = ∑ x, (hit x + hit (Filter.flip i x)) := sum_congr rfl fun x _ => (pair x).symm
    _ = _ := by rw [sum_add_distrib, Equiv.sum_comp, ← two_mul, sum_filter]

/-- Only the paths to errors of the constant pay for the changing edges. -/
private theorem pivot_count (t : DT I) (c : Bool) :
    (∑ i, (pivots t.run i).card) ≤
      2 * ∑ x ∈ univ.filter (fun x => t.run x ≠ c), (t.tested x).card := by
  simp_rw [pivot_pair t.run c]
  rw [← mul_sum, sum_comm]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro x _
  rw [← card_filter]
  exact card_le_card fun i hi => pivot_tested t i x (mem_filter.mp hi).2

private theorem scaled_bound (t : DT I) (c : Bool) (h : ℕ) :
    (∑ i, (pivots t.run i).card) * 2^h ≤
      (univ.filter fun x => t.run x ≠ c).card * (2 * h * 2^h) +
        t.leaves * Fintype.card (Input I) := by
  let E := univ.filter fun x => t.run x ≠ c
  have moment : (∑ x ∈ E, 2^(t.tested x).card) ≤ t.leaves * Fintype.card (Input I) := by
    have cell : Cell univ (∅ : Finset I) := by simp [Cell, Agrees]
    refine (sum_le_sum_of_subset (subset_univ E)).trans ?_
    simpa only [empty_union] using exponential_count t univ _ cell
  have step (d : ℕ) : 2 * d * 2^h ≤ 2 * h * 2^h + 2^d := by
    have b := linear_bound d (h + 1)
    rw [pow_succ] at b
    linarith only [b]
  calc
    _ ≤ 2 * (∑ x ∈ E, (t.tested x).card) * 2^h := Nat.mul_le_mul_right _ (pivot_count t c)
    _ = ∑ x ∈ E, 2 * (t.tested x).card * 2^h := by rw [mul_sum, sum_mul]
    _ ≤ ∑ x ∈ E, (2 * h * 2^h + 2^(t.tested x).card) := sum_le_sum fun x _ => step _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact Nat.add_le_add le_rfl moment

private theorem normalize_count {a e h l n : ℕ} (hn : 0 < (n : ℚ))
    (bound : a * 2^h ≤ e * (2 * h * 2^h) + l * n) :
    (a : ℚ) / n ≤ 2 * h * ((e : ℚ) / n) + l / (2 : ℚ)^h := by
  have hp : (0 : ℚ) < 2^h := pow_pos zero_lt_two _
  have b : (a : ℚ) * 2^h ≤ e * (2 * (h : ℚ) * 2^h) + l * (n : ℚ) := by
    exact_mod_cast bound
  rw [← mul_div_assoc, ← sub_le_iff_le_add', ← sub_div, div_le_div_iff₀ hn hp]
  linarith only [b]

/-- A dyadic form of the relative influence estimate, valid for every
cutoff and every face. Pinned coordinates contribute zero. -/
theorem total_influence_minority (t : DT I) (F : Face I) (h : ℕ) :
    (∑ i, influence t.run F i) ≤
      2 * (h : ℚ) * minority t.run F + (t.leaves : ℚ) / 2^h := by
  obtain ⟨c, best⟩ := exists_minority t.run F
  let u := prune t F
  have eq (i : I) : influence t.run F i =
      ((pivots u.run i).card : ℚ) / Fintype.card (Input I) := by
    rw [← joint_blank, show u.run = rest t.run F from run_prune t F]
    exact (influence_eq (rest t.run F) (F := blank) (i := i) rfl).trans
      (by rw [width_blank, pow_zero, one_mul])
  have loss : minority t.run F =
      ((univ.filter fun x => u.run x ≠ c).card : ℚ) / Fintype.card (Input I) := by
    rw [← best, error, dist_card, show u.run = rest t.run F from run_prune t F]
    rfl
  simp only [eq, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, loss]
  exact (normalize_count (volume_pos I) (scaled_bound u c h)).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr (leaves_prune t F))
      (pow_nonneg zero_le_two _)))

/-- The influence budget for the relative fit. The target tree need
only meet the leaf bound, with no restriction on repeated questions. -/
theorem total_influence_weight (t : DT I) (F : Face I) {s h : ℕ} {α : ℚ}
    (ha : 0 ≤ α) (hh : 1 ≤ h) (size : t.leaves ≤ s) (cap : (s : ℚ) ≤ α * 2^h) :
    (∑ i, influence t.run F i) ≤ 2 * (h : ℚ) * weight t.run α F := by
  have tail : (t.leaves : ℚ) / 2^h ≤ α :=
    (div_le_iff₀ (pow_pos zero_lt_two _)).mpr ((Nat.cast_le.mpr size).trans cap)
  have one : (1 : ℚ) ≤ h := by exact_mod_cast hh
  refine (total_influence_minority t F h).trans ?_
  rw [weight, mul_add]
  exact add_le_add le_rfl (tail.trans (le_mul_of_one_le_left ha (by linarith only [one])))

end Direct.Fit
