import Direct.ExplainGain

/-! Multiplicative drift with the exact cost of the next comparison. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Walk

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field K] {p : Finset I → Finset J → K} {S : Finset I} {d : ℕ}

def price (S : Finset I) : ℚ := 2^S.card
def budget (d : ℕ) : ℚ := 4*2^d

/-- The expected decrease covers the cost of the fresh comparison.
No independence assumption is made on the selected sequence of bits. -/
theorem drift (a : Depth I) (ok : live p S) (low : totalBelow (d+1) p) :
    remain p S * price S ≤
      (remain p S - round a p (remain p) d S) * budget d := by
  let m := left p S
  let V := remain p S
  let gain := fun Z => V - slice a p Z (remain p) d S
  have nonneg (Z) : 0 ≤ gain Z := by
    have e := slice_one a p Z d S
    change 0 ≤ remain p S - _
    linarith only [e,disagree_pos p S Z]
  have eq : mean gain = remain p S - round a p (remain p) d S := by
    unfold gain
    rw [mean_sub,mean_const]
    rfl
  rw [← eq]
  by_cases pos : 0 < left p S
  · obtain ⟨A,common,hit⟩ := active_slices ok low pos
    have cap : left p S ≤ d := by have := left_bound ok low; omega
    have e : V * prob A ≤ mean gain * (2^m*4) := by
      rw [prob,← mean_scale,← mean_right]
      apply mean_mono
      intro Z
      by_cases hz : A Z
      · rw [ind,if_pos hz,mul_one]
        exact slice_gain a pos cap (hit Z hz)
      rw [ind,if_neg hz,mul_zero]
      exact mul_nonneg (nonneg Z) (by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℚ)^m by positivity)
    have c := mul_le_mul_of_nonneg_left common (show 0 ≤ V by unfold V remain; positivity)
    have b := mul_le_mul_of_nonneg_right e (show 0 ≤ (2:ℚ)^d by positivity)
    change V * (2^S.card * 2^m) ≤ V * (prob A * 2^d) at c
    change V * 2^S.card * 2^m ≤ mean gain * (4*2^d) * 2^m
    linarith only [b,c]
  have z : remain p S = 0 := by simp [remain,show left p S = 0 by omega]
  have le : 0 ≤ mean gain := by
    rw [← mean_const (I := J) 0]
    exact mean_mono nonneg
  rw [z,zero_mul]
  exact mul_nonneg le (by unfold budget; positivity)

end Walk

end Direct.Explain
