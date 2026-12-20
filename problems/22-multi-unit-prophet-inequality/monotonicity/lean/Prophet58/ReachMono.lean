import Prophet58.AffineMargin

/-! Extend the loss allowance from the lower left corner of a rectangle. -/
namespace Prophet58.Reach
noncomputable section
open Real Affine
set_option maxHeartbeats 1200000

def budget (K x : ℝ) :=
  K*(15015*x+11750*x^2-1800*x^3) + 10600*x-10300/(K*x)

variable {K M J x y : ℝ}

theorem budget_value (hk : 0 < K) (hm : 0 < M) :
    100000*allowed K M = budget K (size K M/K) := by
  let D := size K M
  have hd : 0 < D := size_pos hk hm
  have h : D/M = 1/D-D/K := by
    field_simp
    linarith only [show D^2*(K+M)=K*M from size_sq hk hm]
  change 100000*(D*Moment.target (D/M) (D/K)-D/400) = budget K (D/K)
  rw [h]
  unfold Moment.target budget
  field_simp
  ring

theorem budget_mono (hk : 0 < K) (h : 0 < x) (hl : x ≤ y) (hu : y ≤ 1/2) :
    budget K x ≤ budget K y := by
  have hy := h.trans_le hl
  have hx := hl.trans hu
  have a : x^2+x*y+y^2 ≤ 3/4 := by
    linarith only [mul_le_mul hx hx h.le (by norm_num),
      mul_le_mul hx hu hy.le (by norm_num),mul_le_mul hu hu hy.le (by norm_num)]
  have p : 0 ≤ 15015+11750*(x+y)-1800*(x^2+x*y+y^2) := by
    linarith only [a,h,hy]
  have b := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 10300 by norm_num)
    (mul_pos hk h) (mul_le_mul_of_nonneg_left hl hk.le)
  unfold budget
  linarith only [mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hl)) p,hl,b]

theorem allowed_right (hk : 4 ≤ K) (hm : 0 < M) (hj : M ≤ J) :
    allowed K M ≤ allowed K J := by
  have p : 0 < K := by linarith only [hk]
  have u := hm.trans_le hj
  have b : size K M ≤ size K J := by
    unfold size
    rw [mul_comm K M,add_comm K M,mul_comm K J,add_comm K J]
    exact size_mono hm hj p
  have y : size K J / K ≤ 1/2 := by
    have g : size K J ^ 2 < K := by
      unfold size
      rw [mul_comm K J,add_comm K J]
      exact size_lt u p
    rw [div_le_iff₀ p]
    nlinarith only [hk,g]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 100000)
  rw [budget_value p hm,budget_value p u]
  exact budget_mono p (div_pos (size_pos p hm) p) (div_le_div_of_nonneg_right b p.le) y

theorem allowed_rectangle {A B : ℝ} (hk : 4 ≤ K) (hm : 4 ≤ M)
    (ha : K ≤ A) (hb : M ≤ B) : allowed K M ≤ allowed A B :=
  (allowed_mono (by linarith : 0 < K) ha hm).trans
    (allowed_right (hk.trans ha) (by linarith) hb)

end
end Prophet58.Reach
