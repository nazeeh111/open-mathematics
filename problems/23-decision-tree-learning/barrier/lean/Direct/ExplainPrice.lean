import Direct.ExplainDrift

/-! Rational weights in the proof of an epoch bound. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

/-- Elementary accounting for the last, possibly overshooting, round. -/
theorem account {b a a' c m r v : ℚ} (pos : 0 < b) (low : b ≤ a) (price : 0 ≤ c)
    (step : a ≤ a'+c) (pos' : 0 < a') (nn : 0 ≤ m)
    (progress : m*c ≤ (m-r)*b) (future : a'*v ≤ b*r) :
    a*v ≤ b*m := by
  have p : 0 ≤ m-r := by
    apply nonneg_of_mul_nonneg_left _ pos
    exact (mul_nonneg nn price).trans progress
  have bigger := mul_le_mul_of_nonneg_left low p
  have cut := mul_le_mul_of_nonneg_left step nn
  have fr : a*r ≤ a'*m := by linarith only [progress,bigger,cut]
  apply le_of_mul_le_mul_left _ pos'
  have help := mul_le_mul_of_nonneg_left future (pos.le.trans low)
  linarith only [help,mul_le_mul_of_nonneg_left fr pos.le]

def quota (d : ℕ) := 4 * 2^d

def multiplier (d x : ℕ) := budget d + (x:ℚ)

theorem nat_budget (d : ℕ) : (quota d : ℚ) = budget d := by
  simp [quota,budget]

theorem budget_pos (d : ℕ) : 0 < budget d := by unfold budget; positivity

theorem factor_bound (d x : ℕ) : budget d ≤ multiplier d x := by
  unfold multiplier
  exact le_add_of_nonneg_right (by positivity)

theorem factor_step (I : Type) (S : Finset I) (d x : ℕ) :
    multiplier d x ≤ multiplier d (x - 2^S.card) + price S := by
  have e : (x:ℚ) ≤ ((x - 2^S.card : ℕ):ℚ) + 2^S.card := by
    exact_mod_cast (show x ≤ x - 2^S.card + 2^S.card by omega)
  unfold multiplier price
  linarith only [e]

end Walk

end Direct.Explain
