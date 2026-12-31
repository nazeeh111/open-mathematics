import Comparison.Bound
import Prophet58.ChannelYoung
import Prophet58.DilationBill

/-!
A uniform price for a power on a rectangle of budgets. Each factor of
the normalized moment is bounded using the two lower endpoints, so the
same integer comparison works for every larger pair of budgets.
-/
namespace Prophet58.Support
open Channel

/-- The quote is in units of 1/S and the weight in units of 1/priceUnit.
The numerator and denominator represent the product of (1+i/l)/(1-i/B)
for i from 0 through j. The caller supplies 1 ≤ l and j+1 ≤ B. -/
def bill (l B j μ fee : ℕ) : Bool :=
  decide (μ * Dilation.upper B l (j+1) * S ≤
    fee * (priceUnit * Dilation.lower B l (j+1)))

variable {l B j μ fee k m : ℕ} {R : ℝ}

theorem bill_iff (hl : 1 ≤ l) (hj : j+1 ≤ B) :
    bill l B j μ fee = true ↔
      weight μ * Dilation.price B l (j+1) ≤ (fee:ℝ)/S := by
  have hp : 0 < (Dilation.lower B l (j+1):ℝ) :=
    Nat.cast_pos.mpr (Dilation.base_pos hl hj)
  rw [bill, decide_eq_true_eq, ← Nat.cast_le (α:=ℝ), weight, Dilation.price,
    div_mul_div_comm, div_le_div_iff₀ (mul_pos unit_pos hp) S_pos]
  simp only [Nat.cast_mul]

theorem bill_sound (hl : 1 ≤ l) (hu : l ≤ k+1) (hj : j+1 ≤ B) (hm : B ≤ m+2)
    (h : bill l B j μ fee = true) :
    factor (k+1) (m+2) (weight μ) j * moment k m j ≤ (fee:ℝ)/S := by
  have a := Dilation.weighted_moment hl hu hm hj
  refine le_trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a (weight_nn μ)))
    ((bill_iff hl hj).mp h)
  unfold factor coeff
  ring

theorem bill_scaled (hl : 1 ≤ l) (hu : l ≤ k+1) (hj : j+1 ≤ B) (hm : B ≤ m+2)
    (h : bill l B j μ fee = true) (hR : 0 ≤ R) :
    factor (k+1) (m+2) (R * weight μ) j * moment k m j ≤ R * ((fee:ℝ)/S) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (bill_sound hl hu hj hm h) hR)
  unfold factor
  ring

end Prophet58.Support
