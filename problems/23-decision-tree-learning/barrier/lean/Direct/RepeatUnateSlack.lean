import Direct.RepeatUnate

/-!
# Numerical slack for the two split tests

The only depth bound needed here is ε·2^D ≥ 16. In particular it holds
when ε·2^D ≥ 16s and the leaf budget is positive. We work over rationals
and write all inverse powers as divisions by positive integers.
-/

noncomputable section
namespace Direct.Repetition.Unate

def tau (D : ℕ) (ε : ℚ) : ℚ := ε / (32 * D)
def eta (D : ℕ) : ℚ := 1 / 2^(8*D)

/-- The mass floor covers four errors in an unconditional estimate.
Even after conditioning at depth D it is at most half the threshold. -/
structure Slack (D : ℕ) (τ η : ℚ) : Prop where
  cap : τ ≤ 1
  tiny : 4 * η ≤ 1 / 2^(3*D)
  floor : (2:ℚ)^D * (1 / 2^(3*D)) ≤ τ / 2

variable {D m : ℕ} {ε τ η : ℚ}

private theorem growth (h : 4 ≤ D) : 4*D ≤ 2^D := by
  induction D, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem parameter_slack (unit : ε ≤ 1) (scale : 16 ≤ ε * 2^D) :
    Slack D (tau D ε) (eta D) := by
  have cut : 4 ≤ D := by
    by_contra small
    have a : (2:ℚ)^D ≤ 2^3 := pow_le_pow_right₀ (by norm_num) (by omega)
    have b := mul_le_mul_of_nonneg_right unit (pow_nonneg zero_le_two D)
    linarith only [scale, a, b]
  have d : (4:ℚ) ≤ D := by
    simpa using (Nat.cast_le (α := ℚ)).mpr cut
  have den : (0:ℚ) < 32 * D := by linarith only [d]
  refine ⟨?_, ?_, ?_⟩
  · rw [tau, div_le_iff₀ den]
    linarith only [unit, d]
  · rw [eta, ← mul_div_assoc, mul_one, div_le_div_iff₀ (pow_pos zero_lt_two _)
      (pow_pos zero_lt_two _), one_mul]
    have h : (2:ℚ)^(2+3*D) ≤ 2^(8*D) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at h
    norm_num at h
    exact h
  have exp : (4:ℚ) * D ≤ 2^D := by
    simpa using (Nat.cast_le (α := ℚ)).mpr (growth cut)
  have prod := mul_le_mul exp scale (by norm_num : (0:ℚ) ≤ 16) (pow_nonneg zero_le_two D)
  rw [tau, ← mul_div_assoc, mul_one, div_div,
    div_le_div_iff₀ (pow_pos zero_lt_two _) (mul_pos den zero_lt_two)]
  calc
    _ = (4 * (D:ℚ) * 16) * 2^D := by ring
    _ ≤ (2^D * (ε * 2^D)) * 2^D :=
      mul_le_mul_of_nonneg_right prod (pow_nonneg zero_le_two _)
    _ = _ := by rw [show 3*D = D+D+D by omega, pow_add, pow_add]; ring

theorem budget_slack {s : ℕ} (pos : 1 ≤ s) (unit : ε ≤ 1) (scale : 16*s ≤ ε * 2^D) :
    Slack D (tau D ε) (eta D) := by
  have one : (1:ℚ) ≤ s := by simpa using (Nat.cast_le (α := ℚ)).mpr pos
  exact parameter_slack unit (le_trans (by linarith only [one] : (16:ℚ) ≤ 16*s) scale)

theorem Slack.nonneg (h : Slack D τ η) : 0 ≤ τ := by
  have nn : (0:ℚ) ≤ 2^D * (1 / 2^(3*D)) :=
    mul_nonneg (pow_nonneg zero_le_two _) (div_nonneg zero_le_one (pow_nonneg zero_le_two _))
  linarith only [nn, h.floor]

theorem Slack.conditional (h : Slack D τ η) : (2:ℚ)^D * η ≤ τ / 4 := by
  have scaled := mul_le_mul_of_nonneg_left h.tiny (pow_nonneg zero_le_two D)
  linarith only [scaled, h.floor, h.nonneg]

/-- The estimate of a conditional probability is clipped to the unit interval. -/
def clip (x : ℚ) : ℚ := min 1 (max 0 x)

theorem clip_close {x y e : ℚ} (lo : 0 ≤ y) (hi : y ≤ 1) (close : |x-y| ≤ e) :
    |clip x - y| ≤ e := by
  obtain ⟨lower, upper⟩ := abs_le.mp close
  by_cases left : x ≤ 0
  · rw [clip, max_eq_left left, min_eq_right zero_le_one, abs_le]
    constructor <;> linarith only [lo, left, lower]
  have pos := le_of_not_ge left
  rw [clip, max_eq_right pos]
  by_cases right : 1 ≤ x
  · rw [min_eq_left right, abs_le]
    constructor <;> linarith only [hi, right, upper]
  rwa [min_eq_right (le_of_not_ge right)]

theorem conditional_close {x y : ℚ} {d : ℕ} (width : d ≤ D) (lo : 0 ≤ y)
    (hi : 2^d * y ≤ 1) (close : |x-y| ≤ η) :
    |clip (2^d * x) - 2^d * y| ≤ 2^D * η := by
  refine clip_close (mul_nonneg (pow_nonneg zero_le_two _) lo) hi ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg zero_le_two _)]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) width) close (abs_nonneg _)
    (pow_nonneg zero_le_two _)

theorem Slack.raw (h : Slack D τ η) {d : ℕ} {p : ℚ}
    (width : d ≤ D) (localBound : τ / 2 ≤ 2^d * p) : 1 / 2^(3*D) ≤ p := by
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_two : (0:ℚ) < 2) d)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) width)
    (div_nonneg zero_le_one (pow_nonneg zero_le_two _))).trans (h.floor.trans localBound)

private theorem scaled_close {x y : ℚ} (close : |x-y| ≤ η) (k : ℕ) :
    |x / 2^k - y / 2^k| ≤ η := by
  rw [← sub_div, abs_div, abs_of_nonneg (pow_nonneg (zero_le_two : (0:ℚ) ≤ 2) k)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans close

/-- Passing the estimated global test at m+1 implies true popularity at m+2. -/
theorem popular_of_pass {p q g r : ℚ} (face : |q-p| ≤ η) (root : |r-g| ≤ η)
    (small : 4 * η ≤ p) (pass : r / 2^(m+1) ≤ q) : g / 2^(m+2) ≤ p := by
  have error := (abs_le.mp (scaled_close root (m+1))).1
  have nn := (abs_nonneg _).trans face
  rw [pow_succ, ← div_div]
  linarith only [pass, small, error, (abs_le.mp face).2, nn]

/-- A truly popular split at m has enough room to pass the test at m+1. -/
theorem pass_of_popular {p q g r : ℚ} (face : |q-p| ≤ η) (root : |r-g| ≤ η)
    (small : 4 * η ≤ p) (popular : g / 2^m ≤ p) : r / 2^(m+1) ≤ q := by
  have error := (abs_le.mp (scaled_close root (m+1))).2
  rw [pow_succ, ← div_div, ← div_div] at error
  rw [pow_succ, ← div_div]
  linarith only [popular, small, error, (abs_le.mp face).1]

end Direct.Repetition.Unate
