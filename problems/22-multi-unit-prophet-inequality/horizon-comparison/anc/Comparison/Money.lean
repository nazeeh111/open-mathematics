import Comparison.Route
import Comparison.Evidence

/-! Check the actual price of a compressed path, including the units of
horizontal position. This formula uses the original two infima. -/
namespace Prophet58.Support.Route
open Set Channel Segment
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200

def audit (a : Angle) (q : Quote) (k m H u saving : ℕ) : Bool :=
  a.valid && a.band.shape u && q.good (layout a) a.low saving &&
  decide (a.band.low = k+1 ∧ a.band.high = k+1 ∧ a.B = m+2 ∧
    0 < H ∧ H ≤ a.tail*S ∧
    (a.band.R*S)^2*((k+1)+(m+2)) ≤ H^2*(k+1)*(m+2))

noncomputable section
variable {k m H u saving : ℕ} {a : Angle} {q : Quote} {ps : List Segment} {d : ℝ}

theorem distance {R : ℕ} (h : (R*S)^2*((k+1)+(m+2)) ≤ H^2*(k+1)*(m+2)) :
    R*(U:ℝ) ≤ H/(S:ℝ)*U*Affine.size (k+1) (m+2) := by
  have v : 0 < (k:ℝ)+1 := by positivity
  have w : 0 < (m:ℝ)+2 := by positivity
  have g : (R:ℝ)*S ≤ H*Affine.size (k+1) (m+2) := by
    have e := Affine.size_pos v w
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow (H:ℝ)]
    apply le_of_mul_le_mul_right _ (add_pos v w)
    rw [mul_assoc ((H:ℝ)^2),Affine.size_sq v w,← mul_assoc]
    exact_mod_cast h
  have b := (le_div_iff₀ S_pos).mpr g
  rw [mul_right_comm (H/(S:ℝ)),div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right b U_pos.le

theorem pay (v : audit a q k m H u saving = true)
    (f : run k m H q.height a 0 u ps = true) (e : 1/d ≤ (saving:ℝ)/S) :
    Quote.Paid d k m := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨va,shape⟩,fee⟩,l,h,B,p,z,t⟩ := v
  have b := Angle.good va
  have grid : Grid a H := ⟨div_pos (Nat.cast_pos.mpr p) S_pos,
    (div_le_iff₀ S_pos).mpr (by exact_mod_cast z),b.forLow,b.grid,b.radius⟩
  obtain ⟨W,ok,g⟩ := bound grid shape f
  simp only [Quote.good,layout,Bool.and_eq_true,decide_eq_true_eq,l,h,B] at fee
  obtain ⟨⟨lo,bi⟩,deg,rate,limit⟩ := fee
  refine ⟨a.low.deg,_,_,W,by omega,ok,?_⟩
  have rs := Band.scale_pos b.grid
  have kp : (5:ℝ) ≤ k+1 := by exact_mod_cast b.cap.trans l.le
  have ku : (k:ℝ)+1 ≤ (k+1:ℕ) := by simp
  have ml : ((m+2:ℕ):ℝ) ≤ (m:ℝ)+2 := by simp
  have y := (allow_estimate lo kp ku ml).trans (Quote.rate_bound (Nat.succ_pos k) rate)
  have ch := bill_scaled (Nat.succ_pos k) (le_refl (k+1)) deg (le_refl (m+2)) bi rs.le
  have j := allow_target lo kp ku ml
  have pos : 0 ≤ factor (k+1) (m+2) (a.low.amount a.band) a.low.deg *
      moment k m a.low.deg := by
    have w := ok.free
    exact mul_nonneg (by unfold factor; positivity) (moment_positive k m _).le
  rw [show Prophet58.scale k m = Affine.size (k+1) (m+2) by
    unfold Prophet58.scale Affine.size
    rw [show (k:ℝ)+m+3=(k+1:ℝ)+(m+2:ℝ) by ring]]
  exact Quote.cash g pos y ch (by positivity) (Quote.price_bound limit e)
    j (by positivity) rs.le (distance t)

end
end Prophet58.Support.Route
