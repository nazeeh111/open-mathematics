import Prophet58.EnvelopeRun

/-! Detect a near-maximizing action in each of two ranges by integrating
a nonnegative continuous triangular function against the beta measure. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Set Threshold

theorem positive (k M : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) (nn : ∀ x ∈ unit, 0 ≤ f x)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (w : 0 < f p) :
    0 < supply k M f := by
  apply mul_pos (by positivity : 0 < (k:ℝ)+M+2)
  apply mul_pos (norm_pos k M)
  refine intervalIntegral.integral_pos zero_lt_one
    ((dens_cont k M).mul hf).continuousOn ?_ ?_
  · intro x hx
    exact mul_nonneg (weight_pos k M ⟨hx.1.le,hx.2⟩) (nn x ⟨hx.1.le,hx.2⟩)
  · refine ⟨p,⟨hp.1.le,hp.2.le⟩,mul_pos ?_ w⟩
    exact mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)

def left (a x : ℝ) := max 0 (a-x)
def right (a x : ℝ) := max 0 (a-(1-x))
def fee (k M : ℕ) (a : ℝ) :=
  min (supply k M (left a)) (supply k M (right a))

theorem left_cont (a : ℝ) : Continuous (left a) := by unfold left; fun_prop
theorem right_cont (a : ℝ) : Continuous (right a) := by unfold right; fun_prop

theorem fee_pos (k M : ℕ) {a : ℝ} (ha : 0 < a) (ua : a < 1) :
    0 < fee k M a := by
  apply lt_min
  · apply positive k M (left_cont a) (fun _ _ => le_max_left _ _)
      (p:=a/2) ⟨by linarith only [ha],by linarith only [ua]⟩
    exact lt_of_lt_of_le (by linarith only [ha] : 0 < a-a/2) (le_max_right _ _)
  · apply positive k M (right_cont a) (fun _ _ => le_max_left _ _)
      (p:=1-a/2) ⟨by linarith only [ua],by linarith only [ha]⟩
    exact lt_of_lt_of_le (by linarith only [ha] : 0 < a-(1-(1-a/2))) (le_max_right _ _)

def cap (c r x : ℝ) := x+c*weight r x

theorem cap_cont (c r : ℝ) : Continuous (cap c r) := by unfold cap weight; fun_prop

theorem get_point {F : Law} {c r : ℝ} (k M : ℕ) {g : ℝ → ℝ}
    (hg : Continuous g)
    (h : supply k M (cap c r) < prophet F (k+M+2) (k+1) + c*supply k M g) :
    ∃ p ∈ unit, cap c r p < integrated F p + c*g p := by
  by_contra! he
  have b : supply k M (integrated F + c • g) ≤ supply k M (cap c r) :=
    supply_mono k M ((continuous_reward F).add ((by simp only [Pi.smul_def,smul_eq_mul]; exact continuous_const.mul hg : Continuous (c • g))))
      (cap_cont c r) he
  rw [supply_add k M (continuous_reward F) ((by simp only [Pi.smul_def,smul_eq_mul]; exact continuous_const.mul hg : Continuous (c • g))),
    interchange,supply_mul] at b
  exact (not_lt.mpr b) h

theorem actions {F : Law} {a c r : ℝ} (k M : ℕ)
    (hr : 0 ≤ r) (ur : r ≤ 1) (hc : 0 < c)
    (bound : ∀ p ∈ unit, integrated F p ≤ cap c r p)
    (h : supply k M (cap c r) < prophet F (k+M+2) (k+1)+c*fee k M a) :
    (∃ p ∈ unit, p ≤ a ∧ p+c*(r-a) ≤ integrated F p) ∧
    (∃ q ∈ unit, 1-a ≤ q ∧ q+c*(1-2*a) ≤ integrated F q) := by
  constructor
  · obtain ⟨p,hp,e⟩ := get_point k M (left_cont a) (h.trans_le
      (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le) _))
    have t : p ≤ a := by
      by_contra! fail
      rw [left,max_eq_left (sub_nonpos.mpr fail.le),mul_zero,add_zero] at e
      exact (not_lt.mpr (bound p hp)) e
    refine ⟨p,hp,t,?_⟩
    rw [cap,weight,left,max_eq_right (sub_nonneg.mpr t)] at e
    linarith only [e,mul_nonneg hc.le hp.1,
      mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr ur) hp.1)]
  · obtain ⟨q,hq,e⟩ := get_point k M (right_cont a) (h.trans_le
      (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le) _))
    have t : 1-a ≤ q := by
      by_contra! fail
      rw [right,max_eq_left (by linarith only [fail] : a-(1-q) ≤ 0),mul_zero,add_zero] at e
      exact (not_lt.mpr (bound q hq)) e
    refine ⟨q,hq,t,?_⟩
    rw [cap,weight,right,max_eq_right (by linarith only [t] : 0 ≤ a-(1-q))] at e
    linarith only [e,mul_nonneg hc.le (mul_nonneg hr (sub_nonneg.mpr hq.2)),
      mul_nonneg hc.le (sub_nonneg.mpr hq.2),
      mul_nonneg hc.le (sub_nonneg.mpr t)]

end
end Prophet58.CurveTransfer
