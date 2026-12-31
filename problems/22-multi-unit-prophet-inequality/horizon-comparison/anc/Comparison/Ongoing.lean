import Comparison.Steps
import Comparison.Range

/-! A single test for every pass budget at or above a prescribed
integer. The support line has not assumed a cap on the cutoff. -/
namespace Prophet58.Support.Delay
open Channel Set Segment
set_option maxHeartbeats 3500000
set_option maxRecDepth 5700

def audit (a : Angle) (q : Quote) (k h C u s : ℕ) : Bool :=
  a.valid && a.band.shape u && waitOK a h C &&
  allow (k+1) a.B q.dlo q.dhi q.loss &&
  bill (k+1) a.B a.low.deg a.low.mu q.fee &&
  decide (0 < h ∧ h ≤ a.tail*S ∧ 18 ≤ a.B ∧ a.low.deg+1 ≤ a.B ∧
    S^2*(k+1) ≤ q.rate*S*(k+1) + q.loss*q.dlo ∧
    s ≤ q.loss ∧
    (q.height*S + q.rate*q.fee)*a.band.R*S ≤ h*q.dlo*(q.loss-s))

noncomputable section
variable {k m u s h C : ℕ} {a : Angle} {q : Quote} {ps : List Block} {p : Rate} {d : ℝ}

theorem paid (h₀ : audit a q k h C u s = true)
    (r : walk a k h C q.height 0 u p ps = true)
    (e : 1/d ≤ (s:ℝ)/S) (lo : a.B ≤ m+2) :
    Quote.Paid d k m := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨av,au⟩,delay⟩,az⟩,ab⟩,hp,ht,bp,hj,rate,sm,z⟩ := h₀
  have b := Angle.good av
  have grid : Grid a h := ⟨div_pos (Nat.cast_pos.mpr hp) S_pos,
    (div_le_iff₀ S_pos).mpr (by exact_mod_cast ht),b.forLow,b.grid,b.radius⟩
  have setup : Setting a m h C := ⟨grid,delay,by omega,lo⟩
  obtain ⟨W,c,root⟩ := bound setup au r
  have rs := (Band.scale_pos b.grid).le
  refine ⟨a.low.deg,_,_,W,by omega,c,?_⟩
  have kp : (5:ℝ) ≤ k+1 := by
    have w := az
    simp only [allow,decide_eq_true_eq] at w
    exact_mod_cast w.1
  have ku : (k:ℝ)+1 ≤ (k+1:ℕ) := by simp
  have ml : (a.B:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast lo
  have cash := (allow_estimate az kp ku ml).trans (Quote.rate_bound (Nat.succ_pos k) rate)
  have ch := bill_scaled (Nat.succ_pos k) (le_refl (k+1)) hj lo ab rs
  obtain ⟨j₀,j₁⟩ := allow_bounds az kp ku ml
  have dl : (q.dlo:ℝ)/S ≤ Affine.size (k+1) (m+2) := by
    rw [← div_div,Nat.cast_succ] at j₁
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < (k:ℝ)+1)).mp j₁
  have pos : 0 ≤ factor (k+1) (m+2) (a.band.scaleX * weight a.low.mu) a.low.deg *
      moment k m a.low.deg := by
    have w := c.free
    exact mul_nonneg (by unfold factor; positivity) (moment_positive k m _).le
  have z0 := Route.raw_price z sm e
  have r0 : 0 ≤ q.loss/(S:ℝ)-1/d := sub_nonneg.mpr
    (e.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr sm) S_pos.le))
  have tail := mul_le_mul_of_nonneg_right z0 U_pos.le
  have endgame : a.band.scaleX*(q.height/(S:ℝ)+q.rate/(S:ℝ)*(q.fee/S)) ≤
      (h/(S:ℝ)*U)*(q.dlo/(S:ℝ))*(q.loss/(S:ℝ)-1/d) := by
    unfold Band.scaleX
    linarith only [tail]
  have v := Route.settle root pos cash ch (by positivity) endgame
  rw [show Prophet58.scale k m = Affine.size (k+1) (m+2) by
    unfold Prophet58.scale Affine.size
    rw [show (k:ℝ)+m+3=(k+1:ℝ)+(m+2:ℝ) by ring]]
  change _ ≤ h/(S:ℝ)*U*(Affine.size (k+1) (m+2) * Moment.target
    (Affine.size (k+1) (m+2)/(m+2)) (Affine.size (k+1) (m+2)/(k+1)) - Affine.size (k+1) (m+2)/d)
  rw [show Affine.size (k+1) (m+2) / d=Affine.size (k+1) (m+2)*(1/d) by ring,← mul_sub,← mul_assoc (h/(S:ℝ)*U)]
  exact v.trans (mul_le_mul (mul_le_mul_of_nonneg_left dl (by positivity))
    (sub_le_sub_right j₀ _) r0 (by have := c.scale; exact (mul_pos this (Affine.size_pos
      (by positivity) (by positivity))).le))

end
end Prophet58.Support.Delay
