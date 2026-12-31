import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace PlaneSix

/-- Three values of a single colour proportion and three nonnegative
companion values.  The companion already includes its multiplier. -/
theorem path_scalar (a b c p q r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (b-a)*(c-b) ≤ b*q + ((b-a)^2 + (c-b)^2)/8 +
      2*((b+q-(a+p))^2 + (c+r-(b+q))^2) := by
  rcases le_total a b with hab | hba
  · nlinarith [sq_nonneg (b-a-4*(c+r-(b+q))),
      sq_nonneg (c-b), sq_nonneg (b+q-(a+p)),
      mul_nonneg (sub_nonneg.mpr hab) hr, mul_nonneg ha hq]
  rcases le_total c b with hcb | hbc
  · nlinarith [sq_nonneg (b-c-4*(a+p-(b+q))),
      sq_nonneg (b-a), sq_nonneg (c+r-(b+q)),
      mul_nonneg (sub_nonneg.mpr hcb) hp, mul_nonneg hc hq]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hbc),
      mul_nonneg hb hq, sq_nonneg (b-a), sq_nonneg (c-b),
      sq_nonneg (b+q-(a+p)), sq_nonneg (c+r-(b+q))]

end PlaneSix
