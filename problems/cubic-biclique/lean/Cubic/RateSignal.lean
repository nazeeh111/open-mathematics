import Cubic.RateCov

/-! Detect the fourth moment using only the first of the three spins.
No division by the common-neighbour sum is needed. -/
noncomputable section
namespace Cubic.Rate
open Finset Pair Stability

variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

noncomputable def signal (W : Matrix S S ℝ) (μ : S → ℝ) (x : S) (p : Fin 3 → S) :=
  av μ fun y => centered W x y * deviation W μ p y

theorem deviation_head (h : Normal W μ) (y : S) (f : S → ℝ) :
    av (law μ) (fun p => deviation W μ p y * f (p 0)) =
      av μ (fun i => W i y * f i) - marginal W μ y * av μ f := by
  simp only [deviation,sub_mul,mul_right_comm (common W μ _) (marginal W μ y),
    av_sub,av_right,feature_head h,common_head h]
  rw [mul_comm (av μ f)]

theorem signal_head (h : Normal W μ) (x : S) :
    av (law μ) (fun p => signal W μ x p * test W μ x (p 0)) =
      -av μ (fun i => test W μ x i ^ 2) := by
  simp only [signal,← av_right μ]
  rw [av_comm]
  have hmean (y : S) :
      av (law μ) (fun p => centered W x y * deviation W μ p y * test W μ x (p 0)) =
        av μ (fun i => centered W x y * W i y * test W μ x i) := by
    simp only [mul_assoc,av_mul,deviation_head h,test_zero h,mul_zero,sub_zero]
  simp only [hmean]
  rw [av_comm]
  calc
    _ = av μ (fun i => -1 * test W μ x i ^ 2) := by
      apply av_congr
      intro i
      have he : av μ (fun y => centered W x y * W i y) = 0 - test W μ x i := by
        rw [test_av,← row_zero h x,← av_sub]
        exact av_congr _ fun y => by simp only [centered,Matrix.of_apply]; ring
      rw [av_right,he]
      ring
    _ = _ := by rw [av_mul,neg_one_mul]

theorem signal_lower (h : Normal W μ) (x : S) :
    av μ (fun i => test W μ x i ^ 2) ≤ av (law μ) (fun p => signal W μ x p ^ 2) := by
  have h0 : 0 ≤ av (law μ) (fun p => signal W μ x p ^ 2 +
      2 * (signal W μ x p * test W μ x (p 0)) + test W μ x (p 0) ^ 2) :=
    av_nn (law_nn h) fun p => by
      linarith only [sq_nonneg (signal W μ x p + test W μ x (p 0))]
  rw [av_add,av_add,av_mul,signal_head h,head_mean h (fun i => test W μ x i ^ 2)] at h0
  linarith only [h0]

theorem signal_square (h : Normal W μ) (x : S) (p : Fin 3 → S) :
    signal W μ x p ^ 2 ≤ 4 * common W μ p ^ 2 := by
  let g (y : S) := feature W p y + common W μ p * marginal W μ y
  have hb : av μ (marginal W μ) = 1 := marginal_mean h (K_pos h)
  have hm : av μ g = 2 * common W μ p := by
    unfold g
    rw [av_add,av_mul,hb,mul_one,two_mul]
    rfl
  have hs (y : S) : |centered W x y * deviation W μ p y| ≤ g y := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (entry h x y)).trans
    have hy : 0 ≤ marginal W μ y := div_nonneg (outer_nonneg h y) (K_pos h).le
    simpa only [abs_of_nonneg (feature_nn h p y),
      abs_of_nonneg (mul_nonneg (common_nn h p) hy)] using
        abs_sub (feature W p y) (common W μ p * marginal W μ y)
  have habs : |signal W μ x p| ≤ 2 * common W μ p := by
    rw [← hm,signal,av,av]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul,abs_of_nonneg (h.mass y)]
    exact mul_le_mul_of_nonneg_left (hs y) (h.mass y)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs,mul_pow] at hsq
  norm_num at hsq
  exact hsq

/-- The factored polynomial handles small and zero weights. -/
theorem transfer {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) (hu : r ≤ 4 * T ^ 2) :
    7 / 25 * r - 1 / 50 * (T - 1) ^ 2 ≤ T * r := by
  rcases le_total (7/25 : ℝ) T with he | he
  · linarith only [mul_le_mul_of_nonneg_right he hr,sq_nonneg (T - 1)]
  have h := mul_nonneg (sq_nonneg (5 * T - 1)) (show 0 ≤ 8 * T + 1 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he)]

theorem weighted_signal (h : Normal W μ) :
    fourth W μ / 5 ≤ av μ (fun x =>
      av (law μ) (fun p => common W μ p * signal W μ x p ^ 2)) := by
  calc
    _ = av μ (fun x =>
          7 / 25 * av μ (fun i => test W μ x i ^ 2) - 1 / 50 * (4 * fourth W μ)) := by
      rw [av_sub,av_mul,av_const h.prob]
      unfold fourth
      ring
    _ ≤ _ := by
      refine av_le h.mass fun x => ?_
      have hp := av_le (law_nn h) (fun p =>
        transfer (common_nn h p) (sq_nonneg _) (signal_square h x p))
      rw [av_sub,av_mul,av_mul] at hp
      linarith only [hp,signal_lower h x,variance h]

end Cubic.Rate
