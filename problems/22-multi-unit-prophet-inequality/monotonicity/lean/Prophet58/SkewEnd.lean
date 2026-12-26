import Prophet58.SkewCushion
import Prophet58.SkewSafety

/-! At any stopping boundary the signed correction is dominated by
the gap to the positive part. -/
namespace Prophet58.Skew
noncomputable section
open Bulk.Normal Heat Real

theorem support {r b : ℝ} (hr : 0 < r) (hb : |b| ≤ r^3/27) (x : ℝ) :
    max 0 x ≤ potential r b x := by
  have a := mul_le_mul_of_nonneg_left (obstacle (x/r)) hr.le
  have p : r*max 0 (x/r)=max 0 x := by
    rw [mul_max_of_nonneg _ _ hr.le,mul_zero,mul_div_cancel₀ _ hr.ne']
  have q : r*(x/r*point (x/r))=x*point (x/r) := by
    rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']
  rw [mul_add,mul_add,p,q] at a
  have l : |b*slope r x| ≤ r*(|x/r| * height (x/r)/27) := by
    rw [abs_mul,Heat.slope,abs_div,abs_mul,abs_neg,abs_of_pos (height_pos _),
      abs_of_pos (by positivity : 0 < r^2)]
    have h := mul_le_mul_of_nonneg_right hb
      (show 0 ≤ |x/r| * height (x/r)/r^2 from
        div_nonneg (mul_nonneg (abs_nonneg _) (height_pos _).le) (by positivity))
    refine h.trans_eq ?_
    field_simp
    ring
  unfold potential call
  linarith only [a,(abs_le.mp l).1]

end
end Prophet58.Skew
