import Comparison.Quantiles
import Comparison.TailCount

/-! A single upper-corner trial applies throughout a rectangle.
The lower bound on the deficit and the upper bound on the ratio
may be chosen locally or uniformly on the rectangle. -/
namespace Prophet58.Channel.Cut
open Set
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {k m K M j rate lo loss : ℕ} {c : Cut}

theorem share (C : Calibration k m) (v : c.ok K M j rate lo loss = true)
    (pos : 0 < c.b) (kl : k ≤ K) (ml : m ≤ M) (h : j ≤ m+1)
    (r : val (k+1) (k+m+3) ≤ rate/(S:ℝ))
    (d : (lo:ℝ)/(S:ℝ)*(loss/S) < deficit C.t) :
    c.credit/(S:ℝ) ≤ Calibration.betaTail (k+j+1) (m+1-j) C.p := by
  obtain ⟨x,_,hl,u,g⟩ := tests v
  have vv : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun L => div_nonneg (online_nonnegative _ _ _)
      (L.positive.le.trans (prophet_min L _ _)))
  have qp : c.point < 1 := by
    have e : 0 < c.a+c.b := by omega
    rw [point,div_lt_one (Nat.cast_pos.mpr e)]
    exact_mod_cast (show c.a < c.a+c.b by omega)
  have t : Calibration.betaTail K (M+2) c.point ≤
      Calibration.betaTail k (m+2) C.p := by
    by_contra! a
    have l : ((m:ℝ)+2)*val (k+1) (k+m+3) ≤ ((M:ℝ)+2)*(rate/(S:ℝ)) :=
      mul_le_mul (by exact_mod_cast (show m+2 ≤ M+2 by omega)) r vv (by positivity)
    have f := mul_le_mul l a.le
      (Affine.tail_nonneg ⟨C.support.1.le,C.support.2.le⟩) (by positivity)
    rw [C.exact_deficit,C.tail_identity] at d
    exact (not_lt_of_ge (f.trans u)) d
  have a : M+1-j+(j+1) = M+2 := by omega
  have b : m+1-j+(j+1) = m+2 := by omega
  have e := Share.corner (j:=j+1) kl
    (show m+1-j ≤ M+1-j by omega) ⟨C.support.1.le,C.support.2⟩ ⟨x.1,qp⟩
    (by rw [a,b]; exact t)
  rw [← Nat.add_assoc,← Nat.add_assoc k] at e
  exact g.trans e

theorem rectangle (C : Calibration k m) (v : c.ok K M j rate lo loss = true)
    (pos : 0 < c.b) (kl : k ≤ K) (ml : m ≤ M) (h : j ≤ m+1)
    (r : val (k+1) (k+m+3) ≤ rate/(S:ℝ))
    (d : (lo:ℝ)/(S:ℝ)*(loss/S) < deficit C.t) :
    sumFee (pay j) C.t ≤ (rate/(S:ℝ))*moment k m j * (1-c.credit/(S:ℝ)) := by
  have vv : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun L => div_nonneg (online_nonnegative _ _ _)
      (L.positive.le.trans (prophet_min L _ _)))
  have t2 := share C v pos kl ml h r d
  have m0 := (moment_positive k m j).le
  have a : 0 ≤ 1 - c.credit/(S:ℝ) :=
    sub_nonneg.mpr ((div_le_one S_pos).mpr (Nat.cast_le.mpr (tests v).2.1))
  refine (pay_truncated C h).trans ?_
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left t2 1) (mul_nonneg vv m0)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r m0) a)

#print axioms rectangle
end
end Prophet58.Channel.Cut
