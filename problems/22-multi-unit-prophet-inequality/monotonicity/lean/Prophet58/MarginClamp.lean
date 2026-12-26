import Prophet58.MarginBeta
import Prophet58.Pricing

/-! A bounded monotone function of the rejection label. It agrees
with the price per rejection on the interior side of the true cutoff. -/
namespace Prophet58.Margin
noncomputable section
open Set MeasureTheory Threshold Calibration
set_option maxHeartbeats 800000

def clamped (H : ℝ → ℝ) (p x : ℝ) := H (min p x)/(1-min p x)
def bill (k m : ℕ) (q : ℝ) (H : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..q, density k m x * H x

variable {k m : ℕ} {p q x : ℝ} {H : ℝ → ℝ}

theorem clamped_cont (hp : p < 1) (hc : Continuous H) :
    Continuous (clamped H p) := by
  have cm : Continuous (fun x => min p x) := continuous_const.min continuous_id'
  exact (hc.comp cm).div (continuous_const.sub cm)
    (fun x => (sub_pos.mpr ((min_le_left p x).trans_lt hp)).ne')

theorem clamped_nn (hp : p ∈ unit) (hn : ∀ x ∈ unit, 0 ≤ H x)
    (hx : x ∈ unit) : 0 ≤ clamped H p x := by
  have u := (min_le_left p x).trans hp.2
  exact div_nonneg (hn _ ⟨le_min hp.1 hx.1,u⟩) (sub_nonneg.mpr u)

theorem clamped_mono (hp : 0 ≤ p) (hp' : p < 1)
    (hn : ∀ x ∈ unit, 0 ≤ H x) (hu : MonotoneOn H unit) :
    MonotoneOn (clamped H p) unit := by
  intro x hx y hy h
  have a : min p x ∈ unit := ⟨le_min hp hx.1,(min_le_left p x).trans hp'.le⟩
  have b : min p y ∈ unit := ⟨le_min hp hy.1,(min_le_left p y).trans hp'.le⟩
  have u : min p x ≤ min p y := min_le_min le_rfl h
  exact (div_le_div_of_nonneg_right (hu a b u) (sub_nonneg.mpr a.2)).trans
    (div_le_div_of_nonneg_left (hn _ b) (sub_pos.mpr ((min_le_left p y).trans_lt hp'))
      (sub_le_sub_left u 1))

theorem clamped_bound (hp : p ∈ unit) (hp' : p < 1) (hu : MonotoneOn H unit)
    (hn : ∀ x ∈ unit, 0 ≤ H x) (hx : x ∈ unit) :
    trimmed H (H p/(1-p)) x = (1-x)*clamped H p x := by
  have pos := sub_pos.mpr hp'
  have hz := div_nonneg (hn _ hp) pos.le
  have e := div_mul_cancel₀ (H p) pos.ne'
  unfold trimmed clamped
  rcases le_total x p with h|h
  · rw [min_eq_right h,mul_div_cancel₀ _ (sub_pos.mpr (h.trans_lt hp')).ne']
    exact min_eq_left ((hu hx hp h).trans (e.symm.le.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hz)))
  · rw [min_eq_left h,mul_comm (1-x)]
    exact min_eq_right ((mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hz).trans
      (e.le.trans (hu hp hx h)))

theorem change_weight (k m : ℕ) (q : ℝ) (F : ℝ → ℝ) :
    ((m:ℝ)+1) * bill k (m+1) q F =
      ((k:ℝ)+m+2) * bill k m q (fun x => (1-x)*F x) := by
  unfold bill
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  unfold density Beta.dens
  dsimp only
  rw [pow_succ (1-x) m]
  linarith only [congrArg (fun u : ℝ => u*(x^k*((1-x)^m*(1-x))*F x))
    (Beta.coefficient k m)]

theorem aggregate_clamped (k m : ℕ) (hp : p ∈ unit) (hp' : p < 1)
    (hu : MonotoneOn H unit) (hn : ∀ x ∈ unit, 0 ≤ H x) :
    aggregate k m (trimmed H (H p/(1-p))) = (m+2:ℝ)*average k (m+2) (clamped H p) := by
  have u := change_weight k (m+1) 1 (clamped H p)
  rw [Nat.cast_succ,show (m:ℝ)+1+1=m+2 by ring,
    show (k:ℝ)+(m+1)+2=k+m+3 by ring] at u
  rw [show (m+2:ℝ)*average k (m+2) (clamped H p) =
      (m+2:ℝ)*bill k (m+2) 1 (clamped H p) by rfl,u]
  unfold aggregate bill
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro x hx
  simp only [clamped_bound hp hp' hu hn hx,density,mul_assoc]

end
end Prophet58.Margin
