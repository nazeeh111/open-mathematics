import Prophet58.SkewTrend
import Prophet58.SkewRange
import Prophet58.SkewCharge

/-! After the skew cancellation, the leading terms are proportional
to the difference between the action and its threshold. -/
namespace Prophet58.Skew
noncomputable section
open Bulk.Normal Set

def amplitude (p t : ℝ) := (2+4*p)* |t| + |h3 t|
def leading (T r a t : ℝ) :=
  (1/2+r*(a*h3 t-2*T*t)/12)*height t

theorem endpoints (t : ℝ) :
    (1/2+amplitude 1 t/21)*height t ≤ 26/100 ∧
    amplitude 0 t^2*height t ≤ 288*(15/1000) ∧
    amplitude 1 t^2*height t ≤ 288*(57/1000) := by
  have h := abs_nonneg t
  have p := leading_p h
  have q := leading_m h
  have a := low1_p h
  have b := low1_m h
  have c := low3_p h
  have d := low3_m h
  rw [abs_height] at p q a b c d
  unfold amplitude
  rw [← abs_h3]
  rcases le_total 0 (h3 |t|) with e|e
  · rw [abs_of_nonneg e]
    exact ⟨by linarith only [p],by linarith only [a],by linarith only [c]⟩
  rw [abs_of_nonpos e]
  exact ⟨by linarith only [q],by linarith only [b],by linarith only [d]⟩

variable {p T r a : ℝ}

theorem amplitude_bound (hp : p ∈ Icc (0:ℝ) 1) (t : ℝ) :
    amplitude p t^2*height t ≤ 288*penalty p := by
  have d : amplitude p t = (1-p)*amplitude 0 t+p*amplitude 1 t := by
    unfold amplitude
    ring
  have q := hp.1
  have u := sub_nonneg.mpr hp.2
  have h := mul_nonneg (mul_nonneg q u)
    (mul_nonneg (sq_nonneg (amplitude 1 t-amplitude 0 t)) (height_pos t).le)
  rw [d]
  unfold penalty
  linarith only [h,mul_le_mul_of_nonneg_left (endpoints t).2.1 u,
    mul_le_mul_of_nonneg_left (endpoints t).2.2 q]

theorem envelope (ht : |T| ≤ 1+2*p) (ha : |a| ≤ 1) (t : ℝ) :
    |a*h3 t-2*T*t| ≤ amplitude p t := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold amplitude
  linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg (h3 t)),
    mul_le_mul_of_nonneg_right ht (abs_nonneg t)]

theorem leading_bounds (hp : p ∈ Icc (0:ℝ) 1) (ht : |T| ≤ 1+2*p)
    (ha : |a| ≤ 1) (hr : 0 ≤ r) (hu : r ≤ 4/7) (t : ℝ) :
    -(r^2)*penalty p ≤ leading T r a t ∧ leading T r a t ≤ 26/100 := by
  have d := abs_le.mp (envelope ht ha t)
  have j := (height_pos t).le
  have e : amplitude p t ≤ amplitude 1 t := by
    unfold amplitude
    linarith only [mul_le_mul_of_nonneg_right hp.2 (abs_nonneg t)]
  have f : 0 ≤ amplitude 1 t := by unfold amplitude;positivity
  have m := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left d.1 hr) j
  have n := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (d.2.trans e) hr) j
  unfold leading
  constructor
  · linarith only [m,mul_nonneg (sq_nonneg (r*amplitude p t-12)) j,
      mul_le_mul_of_nonneg_left (amplitude_bound hp t) (sq_nonneg r)]
  linarith only [n,(endpoints t).1,mul_le_mul_of_nonneg_right hu (mul_nonneg f j)]

end
end Prophet58.Skew
