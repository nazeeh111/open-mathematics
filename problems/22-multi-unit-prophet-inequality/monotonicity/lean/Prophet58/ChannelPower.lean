import Prophet58.ScoreBeta
import Prophet58.Pricing
import Prophet58.Calibrated

/-! A price on the selection odds. It is enough that the continuous
pooling test be convex on the part of the support used in the interior. -/
namespace Prophet58.Channel
noncomputable section
open Set

def odds (p : ℝ) := p/(1-p)
def pay (j : ℕ) (p : ℝ) := (1-p)*(odds p)^(j+1)
def body (j : ℕ) (c p : ℝ) := p*(p / max (1-c) (1-p))^j
def tangent (j : ℕ) (v x : ℝ) :=
  ((j:ℝ)+1)*v^j*x-j*v^(j+1)*(1-x)

variable {x y c h v z : ℝ} {j : ℕ}

theorem body_continuous (j : ℕ) (hc : c < 1) : Continuous (body j c) := by
  have nz (t : ℝ) : max (1-c) (1-t) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hc) (le_max_left _ _))
  unfold body
  fun_prop (disch := exact nz)

theorem body_nn (j : ℕ) (hx : 0 ≤ x) (hc : c < 1) : 0 ≤ body j c x := by
  have z : 0 < max (1-c) (1-x) :=
    lt_of_lt_of_le (sub_pos.mpr hc) (le_max_left _ _)
  exact mul_nonneg hx (pow_nonneg (div_nonneg hx z.le) _)

theorem pay_eq (j : ℕ) (hx : x < 1) : pay j x = x*(odds x)^j := by
  have u := sub_pos.mpr hx
  rw [pay,pow_succ,odds]
  field_simp
  ring

theorem body_eq (j : ℕ) (h : x ≤ c) (hc : c < 1) : body j c x = pay j x := by
  rw [body,max_eq_right (by linarith only [h]),pay_eq j (h.trans_lt hc)]
  rfl

theorem power_line (j : ℕ) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    ((j:ℝ)+1)*v^j*z - j*v^(j+1) ≤ z^(j+1) := by
  rcases le_total v z with h|h
  · have t := Score.slope hv h j
    simp only [pow_succ] at t ⊢
    linarith only [t]
  · have t := Score.tangent hz h j
    simp only [pow_succ] at t ⊢
    linarith only [t]

theorem tangent_lower (j : ℕ) (hv : 0 ≤ v) (hx : 0 ≤ x) (hu : x < 1) :
    tangent j v x ≤ pay j x := by
  have e : 0 < 1-x := sub_pos.mpr hu
  have p : 0 ≤ odds x := div_nonneg hx e.le
  have a : (1-x)*odds x = x := mul_div_cancel₀ _ e.ne'
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (power_line j hv p) e.le)
  rw [mul_sub,mul_left_comm (1-x) _ (odds x),a]
  unfold tangent
  ring

theorem tangent_exact (j : ℕ) (hu : x < 1) :
    tangent j (odds x) x = pay j x := by
  have a : (1-x)*odds x = x := mul_div_cancel₀ _ (sub_pos.mpr hu).ne'
  rw [tangent,pay_eq j hu,pow_succ,
    show (j:ℝ)*(odds x^j*odds x)*(1-x) = j*odds x^j*((1-x)*odds x) by ring,a]
  ring

theorem body_convex (j : ℕ) (hc : c < 1) :
    ConvexOn ℝ (Icc 0 c) (body j c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb s
  have t := (convex_Icc (𝕜:=ℝ) (0:ℝ) c) hx hy ha hb s
  simp only [smul_eq_mul,mem_Icc] at t ⊢
  have u := t.2.trans_lt hc
  let v := odds (a*x+b*y)
  have hv : 0 ≤ v := div_nonneg t.1 (sub_pos.mpr u).le
  rw [body_eq j hx.2 hc,body_eq j hy.2 hc,body_eq j t.2 hc,←tangent_exact j u]
  change tangent j v (a*x+b*y) ≤ _
  have r : tangent j v (a*x+b*y) = a*tangent j v x + b*tangent j v y := by
    have e : 1-(a*x+b*y) = a*(1-x)+b*(1-y) := by linarith only [s]
    unfold tangent
    rw [e]
    ring
  rw [r]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (tangent_lower j hv hx.1 (hx.2.trans_lt hc)) ha) (mul_le_mul_of_nonneg_left
    (tangent_lower j hv hy.1 (hy.2.trans_lt hc)) hb)

theorem tariff (j : ℕ) (hc : 0 < c) (hu : c < 1) :
    Tariff c (pay j) (body j c) 0 0 where
  allowance := le_rfl
  continuous := body_continuous j hu
  convex := body_convex j hu
  interior := by
    intro x _ he
    rw [body_eq j he hu,zero_mul,add_zero]
  forced := by
    intro x he _
    rw [zero_mul]
    exact body_nn _ (hc.le.trans he) hu

theorem pooled_pay {k m : ℕ} (C : Calibration k m) (j : ℕ) :
    sumFee (pay j) C.t ≤ val (k+1) (k+m+3) * aggregate k m (body j C.p) := by
  simpa only [zero_mul,add_zero] using
    charge (tariff j C.support.1 C.support.2) C.pool C.prices

end
end Prophet58.Channel
