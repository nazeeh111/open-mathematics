import Prophet58.HeightBeta
import Prophet58.HeightSample

/-! Compare the clipped envelope with the original one using the
monotonicity of their factors under the beta integral. -/
namespace Prophet58.Height
noncomputable section
open Set Threshold

variable {k m : ℕ}

namespace Cut
variable (A : Cut k m)

theorem product_lower {q : ℝ} (hq : q ∈ unit) :
    A.orig.f q * ramp A.B q ≤ A.f q := by
  have b := zero_lt_one.trans_le A.hb
  have y := A.orig.nn.trans (A.orig.mono hq.1)
  have u := A.orig.mono hq.2
  have w : 0 ≤ ramp A.B q := le_min (mul_nonneg b.le hq.1) zero_le_one
  exact le_min (mul_le_of_le_one_right y (min_le_right _ _))
    (mul_le_mul u (min_le_left _ _) w A.mu_pos.le)

theorem pointwise {q t : ℝ} (hq : q ∈ unit) (ht : t ≤ 1) :
    t * A.orig.f q + A.orig.f (t/A.B) * ramp A.B q ≤
    A.f q + A.orig.f (t/A.B)*t := by
  have b := zero_lt_one.trans_le A.hb
  have e := A.product_lower hq
  rcases le_total q (t/A.B) with h|h
  · have z : ramp A.B q ≤ t :=
      (min_le_left _ _).trans (by rw [mul_comm]; exact (le_div_iff₀ b).mp h)
    have d := mul_nonneg (sub_nonneg.mpr (A.orig.mono h)) (sub_nonneg.mpr z)
    linarith only [e,d]
  have z : t ≤ ramp A.B q := le_min (by rw [mul_comm]; exact (div_le_iff₀ b).mp h) ht
  have d := mul_nonneg (sub_nonneg.mpr (A.orig.mono h)) (sub_nonneg.mpr z)
  linarith only [e,d]

theorem retained :
    share (k+m+2) (k+1) A.B * supply k m A.orig.f ≤ supply k m A.f := by
  let t := share (k+m+2) (k+1) A.B
  let a := A.orig.f (t/A.B)
  have u := at_most_one (k:=k+1) A.hb (show 0 < k+m+2 by omega)
  have p : Continuous (t • A.orig.f) := continuous_const.mul A.orig.cont
  have r : Continuous (a • ramp A.B) := continuous_const.mul (ramp_cont A.B)
  have h : supply k m (t • A.orig.f + a • ramp A.B) ≤
      supply k m (A.f + (fun _ => a*t)) :=
    supply_mono k m (p.add r) (A.cont.add continuous_const) (fun _ v => A.pointwise v u)
  rw [supply_add k m p r,supply_add k m A.cont continuous_const,
    supply_mul,supply_mul,ramp_supply A.hb,supply_const] at h
  change t * supply k m A.orig.f ≤ supply k m A.f
  change t * supply k m A.orig.f + a * (t * ((k:ℝ)+m+2)) ≤
    supply k m A.f + a*t*((k:ℝ)+m+2) at h
  linarith only [h]

end Cut

theorem finite {B z : ℝ} (hb : 1 ≤ B) (hz : 0 < z)
    (gap : val (k+1) (k+m+2) < z * share (k+m+2) (k+1) B) :
    ∃ D : Sample, (∀ i, D.atoms i ≤ B * mean D.law) ∧
      online D.law (k+m+2) (k+1) / prophet D.law (k+m+2) (k+1) < z := by
  obtain ⟨A⟩ := maximizer k m
  let C : Cut k m := ⟨A,B,hb⟩
  apply C.witness hz
  rw [A.sharp,← one_div,div_lt_iff₀ A.fee_pos,mul_assoc] at gap
  exact gap.trans_le (mul_le_mul_of_nonneg_left C.retained hz.le)

theorem error_witness {B z : ℝ} (hb : 1 ≤ B) (hz : z ≤ 1)
    (gap : (Nat.choose (k+m+2) (k+1+1):ℝ) / (((k+m+2:ℕ):ℝ)*B^(k+1)) <
        z - val (k+1) (k+m+2)) :
    ∃ D : Sample, (∀ i, D.atoms i ≤ B * mean D.law) ∧
      online D.law (k+m+2) (k+1) / prophet D.law (k+m+2) (k+1) < z := by
  have x := share_error hb (k+1) (k+m+2) (by omega)
  have y := at_most_one (k:=k+1) hb (show 0 < k+m+2 by omega)
  obtain ⟨A⟩ := maximizer k m
  have a : 0 < val (k+1) (k+m+2) := by rw [A.sharp]; exact inv_pos.mpr A.fee_pos
  apply finite hb (by linarith only [x,y,gap,a])
  linarith only [x,gap,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr y)]

end
end Prophet58.Height
