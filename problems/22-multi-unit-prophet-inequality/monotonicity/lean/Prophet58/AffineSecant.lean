import Prophet58.MomentLoss

/-! Monotonicity of the usable loss estimate in the selection
budget, keeping the rejection budget fixed. -/
namespace Prophet58.Affine
noncomputable section
open Real

def size (K M : ℝ) := √(K*M/(K+M))
def allowed (K M : ℝ) := Moment.estimate K M - size K M / 400

private def poly (M x : ℝ) :=
  M*(15015*x-11750*x^2-1800*x^3) + 11750-7000*x-1500/(M*x)

variable {K M J x y : ℝ}

theorem size_sq (hk : 0 < K) (hm : 0 < M) :
    size K M ^ 2*(K+M) = K*M := by
  rw [size,sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem size_pos (hk : 0 < K) (hm : 0 < M) :
    0 < size K M := by unfold size; positivity

theorem size_lt (hk : 0 < K) (hm : 0 < M) :
    size K M ^ 2 < M := by
  rw [size,sq_sqrt (by positivity),div_lt_iff₀ (by positivity)]
  linarith only [mul_pos hm hm]

theorem size_mono (hk : 0 < K) (hl : K ≤ J) (hm : 0 < M) : size K M ≤ size J M := by
  have hj := hk.trans_le hl
  apply sqrt_le_sqrt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg M)]

private theorem small (hk : 0 < K) (hm : 4 ≤ M) : size K M/M ≤ 1/2 := by
  have p : 0 < M := by linarith only [hm]
  rw [div_le_iff₀ p]
  nlinarith only [hm,size_lt hk p]

private theorem secant (hm : 4 ≤ M) (h : 0 < x) (hl : x ≤ y) (hu : y ≤ 1/2) :
    poly M x ≤ poly M y := by
  have hm' : 0 < M := by linarith only [hm]
  have hy := h.trans_le hl
  have hx := hl.trans hu
  have a := add_le_add hx hu
  have b : x^2+x*y+y^2 ≤ 3/4 := by
    linarith only [mul_le_mul hx hx h.le (by norm_num),
      mul_le_mul hx hu hy.le (by norm_num),mul_le_mul hu hu hy.le (by norm_num)]
  have good : 0 ≤ M*(15015-11750*(x+y)-1800*(x^2+x*y+y^2))-7000 := by
    linarith only [hm,mul_le_mul_of_nonneg_left a hm'.le,mul_le_mul_of_nonneg_left b hm'.le]
  have top := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1500 by norm_num)
    (mul_pos hm' h) (mul_le_mul_of_nonneg_left hl hm'.le)
  unfold poly
  linarith only [mul_nonneg (sub_nonneg.mpr hl) good,top]

private theorem expression (hk : 0 < K) (hm : 0 < M) :
    100000*allowed K M = poly M (size K M/M) := by
  let D := size K M
  have hd : 0 < D := size_pos hk hm
  have h : D/K = 1/D-D/M := by
    field_simp
    linarith only [show D^2*(K+M)=K*M from size_sq hk hm]
  change 100000*(D*Moment.target (D/M) (D/K)-D/400) = poly M (D/M)
  rw [h]
  unfold Moment.target poly
  field_simp
  ring

theorem allowed_mono (hk : 0 < K) (hl : K ≤ J) (hm : 4 ≤ M) :
    allowed K M ≤ allowed J M := by
  have p : 0 < M := by linarith only [hm]
  have hj := hk.trans_le hl
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 100000)
  rw [expression hk p,expression hj p]
  exact secant hm (div_pos (size_pos hk p) p)
    (div_le_div_of_nonneg_right (size_mono hk hl p) p.le) (small hj hm)

end
end Prophet58.Affine
