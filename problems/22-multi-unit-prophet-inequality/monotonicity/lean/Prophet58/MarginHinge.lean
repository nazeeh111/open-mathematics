import Prophet58.MarginCoupon
import Prophet58.MarginQuote

/-! The price of the single hinge at a common selection and rejection
budget. The true cutoff may be smaller than the proposed cutoff. -/
namespace Prophet58.Margin.Offer
noncomputable section
open Set Threshold Calibration Affine Affine.Grid
set_option maxHeartbeats 1000000

def majorant (a s p : ℝ) := s*(1-a)*hinge a p

variable {q a s : ℝ}

theorem majorant_pays (hs : 0 ≤ s) (p : ℝ) :
    fee (coupon a s) p ≤ majorant a s p := by
  unfold fee coupon majorant
  rcases le_total p a with h|h
  · simp [hinge,max_eq_left (sub_nonpos.mpr h)]
  rw [← mul_assoc,mul_comm (1-p)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hs) (le_max_left _ _)

theorem price_formula (k m : ℕ) (ha : 0 ≤ a) (ho : a ≤ q) (s : ℝ) :
    Margin.price k m q (m+2:ℝ) (majorant a s) =
      (k+m+3:ℝ)*(s*(1-a))*call k (m+1) a q := by
  have u : bill k (m+1) q (majorant a s) = s*(1-a)*bill k (m+1) q (hinge a) := by
    unfold bill
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [majorant]
    ring
  rw [Margin.price,u,hinge_bill k (m+1) ha ho,← mul_assoc _ (_ / _),
      mul_div_cancel₀ _ (by positivity : (m+2:ℝ) ≠ 0)]
  ring

theorem charge_sound {d : Data} {i k m v u z : ℕ} (C : Calibration i m)
    (h : table d v u = true) (len : d.n = m+1) (hi : i ≤ k)
    (pc : Grid.price (k+1) (m+2) v z = true)
    (ch : quoteTest k m d.a v u d.root z = true)
    (lost : z/(S:ℝ) < deficit C.t) : cost (m+2) C.t ≤ z/(S:ℝ) := by
  have t := pricing h
  have a := t.pos
  have b := t.order
  have top := t.last
  let s := (u:ℝ)/1000
  have hs : 0 ≤ s := by unfold s; positivity
  have f : 0 ≤ s*(1-d.low) := mul_nonneg hs (sub_nonneg.mpr (b.trans top.le))
  have eq := h
  simp only [table,Bool.and_eq_true,decide_eq_true_eq] at eq
  have hv : v ≤ P := eq.1.1.2.le
  have ha : d.a ≤ P := eq.1.1.1.2.le.trans hv
  simp only [Grid.price, Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
    Bool.and_eq_true,decide_eq_true_eq] at pc
  have cut := (integral_price k (m+2) v z hv pc.2).trans_lt lost
  push_cast at cut
  have vr : val (i+1) (i+m+3) ≤ 1 := by
    have g := (div_nonneg (Nat.cast_nonneg z) Spos.le).trans_lt lost
    rw [C.exact_deficit] at g
    exact (sub_pos.mp (pos_of_mul_pos_right g (by positivity))).le
  have hrate : (m+2:ℝ)*val (i+1) (i+m+3) ≤ m+2 :=
    mul_le_of_le_one_right (by positivity) vr
  have root := last_sample d
  rw [← Nat.cast_succ] at root
  have ok : ConvexOn ℝ (Icc 0 (v/(P:ℝ))) (majorant d.low s) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ l r hl hr sum
    simp only [smul_eq_mul,majorant]
    have step : hinge d.low (l*x+r*y) ≤ l*hinge d.low x + r*hinge d.low y := by
      apply max_le
      · exact add_nonneg (mul_nonneg hl (le_max_left _ _)) (mul_nonneg hr (le_max_left _ _))
      unfold hinge
      linarith only [congrArg (fun z : ℝ => z*d.low) sum,
        mul_le_mul_of_nonneg_left (le_max_right 0 (x-d.low)) hl,
        mul_le_mul_of_nonneg_left (le_max_right 0 (y-d.low)) hr]
    linarith only [mul_le_mul_of_nonneg_left step f]
  have hm : MonotoneOn (majorant d.low s) unit := fun x _ y _ hxy =>
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right hxy _)) f
  have cost := priced_program (H := majorant d.low s) C hi le_rfl (by omega : m+2 ≤ d.n+1) hrate cut
    (continuous_const.mul (hinge_cont _)) ok hm
    (fun _ _ => mul_nonneg f (le_max_left _ _)) (fun _ _ _ => majorant_pays hs _) t root
  rw [price_formula _ _ a.le b] at cost
  exact cost.trans (cost_ok ha hv ch)

end
end Prophet58.Margin.Offer
