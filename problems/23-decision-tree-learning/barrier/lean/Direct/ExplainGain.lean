import Direct.ExplainPair

/-! Quantitative progress conditional on an active mask. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

theorem linear_pow (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n h => rw [pow_succ]; omega

/-- For j equal to the ceiling of m/2, a disagreement rate below
m/(4·2^m) lets the retained stage save at least m/4 in expectation. -/
theorem half_gain {m k : ℕ} {q : ℚ} (hk : k+1+m/2 = m)
    (near : q * 2^m * 4 < m) :
    (m:ℚ) ≤ ((k:ℚ)+1) * (1 - 2^(k+1) * q) * 4 := by
  have le : (m:ℚ) ≤ 2 * 2^(m/2) := by
    have a := linear_pow (m/2)
    exact_mod_cast (show m ≤ 2*2^(m/2) by omega)
  have half : q * 2^(k+1) * 2 ≤ (1:ℚ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℚ)^(m/2) by positivity)
    have e : (2:ℚ)^m = 2^(k+1) * 2^(m/2) := by rw [← pow_add,hk]
    rw [e] at near
    linarith only [near,le]
  have bound : (m:ℚ) ≤ 2*((k:ℚ)+1) := by
    exact_mod_cast (show m ≤ 2*(k+1) by omega)
  have pos := mul_le_mul_of_nonneg_left half (show 0 ≤ (k:ℚ)+1 by positivity)
  linarith only [bound,pos]

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K]
  {p : Finset I → Finset J → K} {S : Finset I} {Z : Finset J} {d : ℕ}

theorem slice_gain (a : Depth I) (pos : 0 < left p S) (cap : left p S ≤ d)
    (active : 1 ≤ disagree p S Z * 2^left p S) :
    remain p S ≤ (remain p S - slice a p Z (remain p) d S) * (2^left p S * 4) := by
  let m := left p S
  let q := disagree p S Z
  by_cases big : (m:ℚ) ≤ q * 2^m * 4
  · have en := mul_le_mul_of_nonneg_right (slice_one a p Z d S)
      (show 0 ≤ (2:ℚ)^m * 4 by positivity)
    change (m:ℚ) ≤ (remain p S - _) * (2^m * 4)
    unfold q at big
    linarith only [en,big]
  let k := (m-1)/2
  have hk : k+1+m/2 = m := by unfold k m; omega
  have hg := half_gain hk (lt_of_not_ge big)
  have enough : k ≤ d := by unfold k m; omega
  let c := ((k:ℚ)+1)*(1-2^(k+1)*q)
  have posc : 0 ≤ c := by
    change (m:ℚ) ≤ c * 4 at hg
    linarith only [hg,show (0:ℚ) ≤ m by positivity]
  have save : slice a p Z (remain p) d S ≤ remain p S - c*q :=
    slice_bound a (fun _ _ h => pair_many a h enough)
  have le : c*q ≤ remain p S - slice a p Z (remain p) d S := by linarith only [save]
  have act : 1 ≤ q * 2^m := active
  have b := mul_le_mul_of_nonneg_left act posc
  have e := mul_le_mul_of_nonneg_right le (show 0 ≤ (2:ℚ)^m by positivity)
  change (m:ℚ) ≤ c*4 at hg
  change (m:ℚ) ≤ _ * (2^m * 4)
  linarith only [hg,b,e]

end Walk

end Direct.Explain
