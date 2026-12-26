import Prophet58.DilationInput
import Prophet58.ChannelLoss

/-! Numerical lower bounds for the longer-horizon loss. -/
namespace Prophet58.Dilation
noncomputable section
open Channel Real
set_option maxHeartbeats 1350000

variable {m : Meta} {z : Slower}

structure LossRates (z : Slower) : Prop where
  lo : 5 ≤ z.l
  bp : 0 < (z.B:ℝ)
  cap : z.u ≤ z.radius^2
  factor : (micro z.sq)^2*((z.B:ℝ)+z.u) ≤ z.B
  lower : (micro z.ex)^2*z.u*((z.B:ℝ)+z.u) ≤ z.B
  inverse : (micro z.inv)^2*z.u ≤ 1
  maxD : micro z.d ≤ 1
  smallest : (z.radius:ℝ)/z.B ≤ micro z.d
  target : micro z.loss ≤ micro z.sq * Moment.target (micro z.d) (micro z.ex)
  rate : 1 ≤ micro z.rate + micro z.loss * micro z.inv

theorem Checks.prices (h : Good m) (f : Checks z m) : LossRates z := by
  have a := (Nat.cast_le (α:=ℝ)).mpr f.factor
  have b := (Nat.cast_le (α:=ℝ)).mpr f.lowerE
  have c := (Nat.cast_le (α:=ℝ)).mpr f.inverse
  have d := (Nat.cast_le (α:=ℝ)).mpr f.upperD
  have e := (Nat.cast_le (α:=ℝ)).mpr f.target
  have g := (Nat.cast_le (α:=ℝ)).mpr f.rate
  have bp : 0 < (z.B:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2000).trans_le f.b)
  push_cast at a b c d e g
  refine ⟨h.lo.trans f.lo,bp,f.cap,?_,?_,?_,(div_le_one S_pos).mpr
    (Nat.cast_le.mpr f.maxD),?_,?_,?_⟩
  · norm_num [S,micro] at a ⊢
    linarith only [a]
  · norm_num [S,micro] at b ⊢
    linarith only [b]
  · norm_num [S,micro] at c ⊢
    linarith only [c]
  · rw [micro,div_le_div_iff₀ bp S_pos]
    linarith only [d]
  · norm_num [S,micro,Moment.target] at e ⊢
    linarith only [e]
  · norm_num [S,micro] at g ⊢
    linarith only [g]

end
end Prophet58.Dilation
