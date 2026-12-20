import Direct.FanAverage
import Direct.FanRose

/-! Uniform error and explicit leaf count for depth truncation, with the constants of the conversion. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def loss (u t : DT I) : ℚ :=
  ∑ x : Input I, if u.run x = t.run x then 0 else 1

theorem error_count {high : Input I} {t : DT I} {r : ℕ} (h : fresh t)
    (c : ∀ x, count high x t ≤ r) (n : ℕ) :
    loss (trim n t) t ≤ 2^r * scale I n := by
  have total := mul_le_mul_of_nonneg_left (average high h n)
    (show 0 ≤ (2:ℚ)^r by positivity)
  apply le_trans _ total
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  next => exact mul_nonneg (by positivity) (stake_pos _ _ _ _)
  next bad =>
    have small : (1/2:ℚ)^r ≤ stake high x n t :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (c x)).trans
        (stake_bad high x n t bad)
    rw [show (1:ℚ) = 2^r * (1/2:ℚ)^r by rw [← mul_pow];norm_num]
    exact mul_le_mul_of_nonneg_left small (by positivity)

theorem cube_rate (r m : ℕ) :
    (2:ℚ)^r * (3/4:ℚ)^(3*(r+m)) ≤ (1/2:ℚ)^m := by
  rw [pow_mul]
  have u : ((3/4:ℚ)^3)^(r+m) ≤ (1/2:ℚ)^(r+m) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (mul_le_mul_of_nonneg_left u (by positivity)).trans ?_
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem truncate_guarantee {high : Input I} {t : DT I} {r : ℕ} (h : fresh t)
    (c : ∀ x, count high x t ≤ r) (m : ℕ) {e : ℚ} (accuracy : (1/2:ℚ)^m ≤ e) :
    let b := 3*(r+m)
    (trim b t).leaves ≤ 2^b ∧ loss (trim b t) t ≤ (Fintype.card (Input I) : ℚ) * e := by
  refine ⟨trim_size _ _,(error_count h c _).trans ?_⟩
  unfold scale
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((cube_rate r m).trans accuracy) (by positivity)

/-- Endpoints of the two arguments. The comparator and the strategy
may be different ordinary trees with the same truth table. -/
theorem transfer {u t : DT I}
    {P : Point I → ℂ} (p : flat P) (rep : realizes P u)
    {z : Rose} (ok : proper z)
    (embed : ∀ a ∈ (table z).out, ∃ x, (∀ i, safe (x i)) ∧ P x = a)
    {k : ℕ} (given : u.leaves ≤ 2^k)
    (agree : ∀ x, t.run x = u.run x) (h : fresh t)
    {high : Input I} (c : ∀ x, count high x t ≤ (table z).budget)
    (m : ℕ) {e : ℚ} (accuracy : (1/2:ℚ)^m ≤ e) :
    let b := 3*(1+10*k+m)
    (trim b t).leaves ≤ 2^b ∧ loss (trim b t) u ≤ (Fintype.card (Input I) : ℚ) * e := by
  have w := tree_budget u p rep ok embed given
  have q := truncate_guarantee (r := 1+10*k) (high := high) h
    (fun x => (c x).trans (by omega)) m accuracy
  exact ⟨q.1,by simpa only [loss,agree] using q.2⟩

end Direct.Fan
