import Prophet58.MarginCorner
import Prophet58.MarginGuard
import Prophet58.MarginRate

/-! Transfer the price at the lower left corner to a bound on the
pooled rejection mass at every pair in the rectangle. -/
namespace Prophet58.Margin
noncomputable section
open Affine

variable {k m : ℕ} {K L c : ℝ} {x : Box}

def Box.floor (x : Box) := (x.lower:ℝ)/Ledger.S
def Box.mass (x : Box) := (x.t:ℝ) * (1-x.floor/x.u)

theorem Box.positive (h : x.test = true) : 5 ≤ x.l ∧ 13 ≤ x.m := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

theorem size_corner {i j : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hk : i ≤ K) (hl : j ≤ L) :
    size i j ≤ size K L := by
  apply (size_mono hi hk hj).trans
  unfold size
  rw [mul_comm K j,add_comm K j,mul_comm K L,add_comm K L]
  exact size_mono hj hl (hi.trans_le hk)

theorem Box.loss (C : Calibration k m)
    (h : InBox (k+1) (m+2) x) (a : x.test = true) :
    x.floor < deficit C.t := by
  obtain ⟨b,d⟩ := positive a
  have low := (bounds h a).2
  rw [corner a] at low
  have h1 : (4:ℝ) ≤ x.l := by exact_mod_cast (show 4 ≤ x.l by omega)
  have h2 : (4:ℝ) ≤ x.m := by exact_mod_cast (show 4 ≤ x.m by omega)
  have hk : (x.l:ℝ) ≤ k+1 := by exact_mod_cast h.1
  have hm : (x.m:ℝ) ≤ m+2 := by exact_mod_cast h.2.2.1
  have small := Reach.allowed_rectangle h1 h2 hk hm
  have u := size_corner (by linarith only [h1] : (0:ℝ) < x.l)
    (by linarith only [h2] : (0:ℝ) < x.m) hk hm
  have f := Moment.verified_bound (Nat.le_trans (by omega : 4 ≤ x.l) h.1)
    (Nat.le_trans (by omega : 4 ≤ x.m) h.2.2.1) C
  unfold allowed at small
  unfold Box.floor
  linarith only [low,u,f,small,size_pos (by linarith only [h1] : (0:ℝ) < x.l)
    (by linarith only [h2] : (0:ℝ) < x.m)]

theorem cap_rate (C : Calibration k m)
    (hk : (k+1:ℝ) ≤ K) (hc : 0 ≤ c) (hl : c < deficit C.t) :
    val (k+1) (k+m+3) ≤ 1-c/K := by
  have kp : (0:ℝ) < k+1 := by positivity
  apply le_sub_comm.mpr
  refine (div_le_div_of_nonneg_left hc kp hk).trans ?_
  rw [div_le_iff₀ kp,mul_comm]
  rw [C.exact_deficit] at hl
  exact hl.le

theorem Box.rate (C : Calibration k m)
    (h : InBox (k+1) (m+2) x) (a : x.test = true) :
    (m+2:ℝ)*val (k+1) (k+m+3) ≤ x.mass := by
  have p : 0 ≤ x.floor := div_nonneg (Nat.cast_nonneg _) Ledger.S_pos.le
  have r := cap_rate C (K:=x.u) (by exact_mod_cast h.2.1) p (loss C h a)
  exact mul_le_mul (by exact_mod_cast h.2.2.2 : (m+2:ℝ) ≤ x.t)
    r (positive_rate k m).le (Nat.cast_nonneg _)

end
end Prophet58.Margin
