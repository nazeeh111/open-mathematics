import Prophet58.BulkBalance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A single step of the comparison, written in terms of clock values.
The proof interpolates in the probability of ending at the forced boundary. -/
namespace Prophet58.Bulk
noncomputable section
open Real

def pad (h v s : ℝ) := √v*s+(8/5)*h*log (2500*v)

variable {a h p u v w z L A x y g : ℝ} {I : ℝ → ℝ}

theorem pad_nn (hh : 0 ≤ h) (hu : 1/2500 ≤ u) (ha : 0 ≤ A) :
    0 ≤ pad h u A := by
  have t := log_nonneg (by linarith only [hu] : (1:ℝ) ≤ 2500*u)
  unfold pad
  positivity

theorem sqrt_loss (hu : 0 < u) (hv : u ≤ v) (hz : z ≤ v-u)
    (hl : 0 ≤ L) (ha : L ≤ A) :
    √u*A+z*(L/(2*√v)) ≤ √v*A := by
  have pv := hu.trans_le hv
  have r := Real.sqrt_le_sqrt hv
  have b : z ≤ (√v-√u)*(2*√v) := by
    have h := mul_le_mul_of_nonneg_left (show √v+√u ≤ 2*√v by linarith only [r])
      (sub_nonneg.mpr r)
    linarith only [h,sq_sqrt hu.le,sq_sqrt pv.le,hz]
  have t := mul_le_mul_of_nonneg_right b hl
  have q := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr r)
  rw [← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [t,mul_le_mul_of_nonneg_right q (sqrt_nonneg v)]

theorem log_loss (hu : 0 < u) (hv : u ≤ v) (hz : z ≤ v-u) :
    log (2500*u)+z/(√v)^2 ≤ log (2500*v) := by
  have pv := hu.trans_le hv
  have a := log_le_sub_one_of_pos (div_pos hu pv)
  rw [log_div hu.ne' pv.ne'] at a
  rw [sq_sqrt pv.le,log_mul (by norm_num) hu.ne',log_mul (by norm_num) pv.ne']
  have t : (u/v)+(z/v) ≤ 1 := by rw [← add_div,div_le_one pv];linarith only [hz]
  linarith only [a,t]

theorem pad_change (hh : 0 ≤ h) (hu : 0 < u) (hv : u ≤ v) (hz : z ≤ v-u)
    (hl : 0 ≤ L) (ha : L ≤ A) :
    pad h u A+z*deduction h (√v) L ≤ pad h v A := by
  have t := sqrt_loss hu hv hz hl ha
  have s := mul_le_mul_of_nonneg_left (log_loss hu hv hz) hh
  unfold pad deduction
  rw [div_eq_mul_inv z] at s
  rw [div_eq_mul_inv (8/5*h)]
  linarith only [t,s]

theorem pad_balance (hp : 0 ≤ p) (hb : p ≤ 1) (hh : 0 ≤ h)
    (hu : 0 < u) (hw : 0 < w) (hy : u ≤ v) (hz : w ≤ v)
    {c d : ℝ} (hs : c ≤ v-u) (ht : d ≤ v-w)
    (hl : 0 ≤ L) (hx : L ≤ x) (hy' : L ≤ y) (r : ℝ) :
    mix p (pad h u x) (pad h w y)+mix p c d*deduction h (√v) L +
      √v*(r-mix p x y) ≤ pad h v r := by
  have q := mix_mono hp hb (pad_change hh hu hy hs hl hx) (pad_change hh hw hz ht hl hy')
  unfold mix pad at *
  linarith only [q]

theorem combine (hc : Profile I)
    (hp : 0 ≤ p) (hb : p ≤ 1) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hv : 1/2500 ≤ v)
    (hu : 0 < u) (hw : 0 < w) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hs : (1-p)*g*(a*h^2)*g^2 ≤ v-u) (ht : (1-p*g)*(a*h^2)*g^2 ≤ v-w) :
    mix p (pad h u (I x)) (pad h w (I y)) + p*(1-p)*h*g*(y-x) ≤
      pad h v (I (mix p x y)) + charge a h p := by
  let L := min (I x) (I y)
  have hl : 0 ≤ L := le_min (hc.range hx hx').1.le (hc.range hy hy').1.le
  have hr : 1/50 ≤ √v := by
    have hm : 0 < v := by linarith only [hv]
    exact (le_sqrt (by norm_num) hm.le).mpr (by linarith only [hv])
  have s := balance hc hp hb ha hh hg hg' hr hx hx' hy hy' hl rfl
  have b := sub_nonneg.mpr hb
  have c := sub_nonneg.mpr (mul_le_one₀ hb hg hg')
  have tu : u ≤ v := sub_nonneg.mp ((by positivity : 0 ≤ (1-p)*g*(a*h^2)*g^2).trans hs)
  have tw : w ≤ v := sub_nonneg.mp ((by positivity : 0 ≤ (1-p*g)*(a*h^2)*g^2).trans ht)
  have t := pad_balance hp hb hh hu hw tu tw hs ht hl (min_le_left _ _)
    (min_le_right _ _) (I (mix p x y))
  rw [show mix p ((1-p)*g*(a*h^2)*g^2) ((1-p*g)*(a*h^2)*g^2) =
    (1-p)*g^2*(a*h^2) by unfold mix;ring] at t
  linarith only [s,t]

end
end Prophet58.Bulk
