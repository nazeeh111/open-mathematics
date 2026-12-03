import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Prophet58.FourRejections

/-- With k selections and r rejections, the complementary prophet cap
is k minus the savings hits plus their cap at r. Here s counts hits. -/
theorem complement_cap (k r s : ℕ) (hs : s ≤ k + r) :
    ((min k (k + r - s) : ℕ) : ℝ) = (k : ℝ) - s + (min r s : ℕ) := by
  by_cases h : s ≤ r
  · have hcap : k ≤ k + r - s := by omega
    rw [min_eq_left hcap, min_eq_right h]
    ring
  · have hr : r ≤ s := by omega
    have hcap : k + r - s ≤ k := by omega
    rw [min_eq_right hcap, min_eq_left hr, Nat.cast_sub hs, Nat.cast_add]
    ring

/-- The coverage test after taking exactly k original selections. -/
theorem complement_slack (k hits onlineSavings prophetSavings ratio : ℝ) :
    (k - hits + onlineSavings) - ratio * (k - hits + prophetSavings) =
      onlineSavings - ratio * prophetSavings + (1 - ratio) * (k - hits) := by
  ring

/-- Concavity at the origin implies antitonicity of the normalized cap.
The single chord inequality supplied here is the concavity input. -/
theorem normalized_cap_antitone (B : ℝ → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (hchord : (a / b) * B b ≤ B a) :
    B b / b ≤ B a / a := by
  have hb := ha.trans_le hab
  apply (le_div_iff₀ ha).mpr
  calc
    B b / b * a = (a / b) * B b := by simp only [div_eq_mul_inv]; ring
    _ ≤ B a := hchord

/-- The hard-law savings gap separates ratios when the short prophet
is at least k and the long prophet is at most k. -/
theorem additive_separation
    (k loss shortOnline shortProphet longOnline longProphet : ℝ)
    (hk : 0 < k) (hLoss : 0 ≤ loss) (hlong : 0 < longProphet)
    (hshortDen : k ≤ shortProphet) (hlongDen : longProphet ≤ k)
    (hshortGap : shortProphet - shortOnline ≤ loss)
    (hlongGap : loss < longProphet - longOnline) :
    longOnline / longProphet < shortOnline / shortProphet := by
  have hs := hk.trans_le hshortDen
  have hy : 0 ≤ loss / k := div_nonneg hLoss hk.le
  have hshortScale := mul_le_mul_of_nonneg_right hshortDen hy
  have hlongScale := mul_le_mul_of_nonneg_right hlongDen hy
  have hcancel : k * (loss / k) = loss := by
    rw [mul_comm, div_mul_cancel₀ _ hk.ne']
  rw [hcancel] at hshortScale hlongScale
  have left : longOnline / longProphet < 1 - loss / k := by
    apply (div_lt_iff₀ hlong).mpr
    nlinarith only [hlongGap, hlongScale]
  have right : 1 - loss / k ≤ shortOnline / shortProphet := by
    apply (le_div_iff₀ hs).mpr
    nlinarith only [hshortGap, hshortScale]
  exact left.trans_le right

/-- Endpoint interpolation given the quadratic upper-chord error and the
concave coverage lower chord. The curvature estimate supplying the
quadratic upper-chord error is a separate input. -/
theorem interpolate_slack
    (w c₀ c₁ p₀ p₁ c p ratio margin err : ℝ)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hr : 0 ≤ ratio)
    (hc : (1 - w) * c₀ + w * c₁ ≤ c)
    (hp : p ≤ (1 - w) * p₀ + w * p₁ + err)
    (h₀ : margin ≤ c₀ - ratio * p₀) (h₁ : margin ≤ c₁ - ratio * p₁) :
    margin - ratio * err ≤ c - ratio * p := by
  have hh₀ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hw₁)
  have hh₁ := mul_le_mul_of_nonneg_left h₁ hw₀
  have hscaled := mul_le_mul_of_nonneg_left hp hr
  nlinarith only [hh₀, hh₁, hc, hscaled]

/-- A convexity chord for f(x)+x²/2 gives the width²/8 interpolation
allowance for f. This is the chord supplied by a curvature floor of −1. -/
theorem quadratic_chord_allowance (a b w fa fb fm : ℝ)
    (h : fm + ((1 - w) * a + w * b)^2 / 2 ≤
      (1 - w) * (fa + a^2 / 2) + w * (fb + b^2 / 2)) :
    fm ≤ (1 - w) * fa + w * fb + (b - a)^2 / 8 := by
  have hs : 0 ≤ ((w - 1 / 2) * (b - a))^2 := sq_nonneg _
  nlinarith only [h, hs]

#print axioms complement_cap
#print axioms complement_slack
#print axioms normalized_cap_antitone
#print axioms additive_separation
#print axioms interpolate_slack
#print axioms quadratic_chord_allowance

end Prophet58.FourRejections
