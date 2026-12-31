import Comparison.Quote
import Prophet58.MomentComplete
import Prophet58.Seed

/-! Application to one pair of budgets. This module has no dependency
on the proofs by cases outside the rectangle. -/
namespace Prophet58.Support
noncomputable section
open Real Channel
set_option maxHeartbeats 1200000

variable {k m j K T : ℕ} {d h μ u s : ℝ} {W : ℕ → ℝ → ℝ}

theorem val_cap (C : Calibration k m) (hk : 4 ≤ k+1) (hm : 4 ≤ m+2) :
    val (k+1) (k+m+3) ≤ 1 - Moment.estimate (k+1) (m+2) / (k+1) := by
  have a := Moment.verified_bound hk hm C
  rw [C.exact_deficit] at a
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [a]

/-- A weak inequality on the price suffices because the stopped loss
estimate on this same calibration is strict. -/
theorem Bound.margin (b : Bound k m j h μ W) (C : Calibration k m)
    (hk : 4 ≤ k+1) (hm : 4 ≤ m+2) (deg : j ≤ m+1)
    (bill : val (k+1) (k+m+3) * moment k m j ≤ u)
    (paid : W (m+2) 0 + factor (k+1) (m+2) μ j * u ≤
      h * (Moment.estimate (k+1) (m+2) - s)) :
    s < deficit C.t - Prophet58.cost (m+2) C.t := by
  have free := b.free
  have f : 0 ≤ factor (k+1) (m+2) μ j := by unfold factor; positivity
  have a := (b.cost C deg).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left bill f)).trans paid)
  linarith only [le_of_mul_le_mul_left a b.scale, Moment.verified_bound hk hm C]


/-- Convert one tree margin to the two separate infima, with any
nonnegative denominator. The zero margin already gives strict decrease. -/
theorem from_margin (C : Calibration k m) (hd : 0 ≤ d)
    (v : Prophet58.scale k m / d < deficit C.t - cost (m+2) C.t) :
    1000/d * requested (k+1) (k+m+2) <
      IID.ratioInf (k+1) (k+m+2) - IID.ratioInf (k+1) (k+m+3) := by
  rw [IID.original (by omega : k+1 ≤ k+m+2),IID.original (by omega : k+1 ≤ k+m+3),
    normalize,← mul_div_assoc,show 1000/d*(Prophet58.scale k m/1000) =
      Prophet58.scale k m/d by ring,lt_sub_iff_add_lt,add_comm]
  refine lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl (lt_min ?_ ?_)) C.comparison
  · exact div_lt_div_of_pos_right v (by positivity)
  have e : (m:ℝ)+2 ≤ (m+2:ℝ)*(k+m+2:ℝ) :=
    le_mul_of_one_le_right (by positivity)
      (by linarith only [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) m])
  have u : 0 ≤ Prophet58.scale k m/d := by unfold Prophet58.scale; positivity
  exact (div_le_div_of_nonneg_left u (by positivity) e).trans_lt
    (div_lt_div_of_pos_right v (by positivity))


/-! Application to a single comparison. -/
theorem Quote.Paid.point (h : Quote.Paid d k m) (hd : 0 ≤ d)
    (hk : 4 ≤ k+1) (hm : 4 ≤ m+2) :
    1/(d*((k:ℝ)+m+2)) * Real.sqrt ((k+1:ℝ)/(((k:ℝ)+m+3)*(m+2))) <
      IID.ratioInf (k+1) (k+m+2) - IID.ratioInf (k+1) (k+m+3) := by
  obtain ⟨j,h',μ,W,g,f,t⟩ := h
  obtain ⟨C⟩ := calibration k m
  have y := mul_le_mul_of_nonneg_right (val_cap C hk hm) (moment_positive k m j).le
  have a := from_margin C hd (f.margin C hk hm g y t)
  unfold requested at a
  push_cast at a
  rw [show (k:ℝ)+m+2+1-(k+1) = m+2 by ring,show (k:ℝ)+m+2+1=k+m+3 by ring] at a
  convert a using 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Prophet58.Support

