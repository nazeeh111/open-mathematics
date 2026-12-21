import Prophet58.TiltLoss
import Mathlib.Tactic.NormNum

/-! A two-point multiplier with a strict second-moment bound but a
positive debit for two choices, five draws. Also a polynomial inequality
for the three translated bumps in the uniform construction. -/

namespace Prophet58.Tilt
noncomputable section
open Set Threshold

/-- L takes values 16/11 and 0 with probabilities 11/16 and 5/16.
Three times the two ordered multipliers are 17/11 and 3. -/
def trial : Profile 1 where
  f := fun u => max (17/11*u) (3*u-1)
  cont := by fun_prop
  left := by norm_num
  right := by norm_num
  range := by
    intro u hu
    norm_num only [Nat.cast_one,mem_Icc]
    refine ⟨le_trans (mul_nonneg (by norm_num) hu.1) (le_max_left _ _),?_⟩
    exact max_le (by linarith only [hu.2]) (by linarith only [hu.2])

theorem moments :
    (11:ℝ)/16+5/16 = 1 ∧
    11/16*(16/11:ℝ)+5/16*0 = 1 ∧
    11/16*(16/11:ℝ)^2+5/16*0^2 < 2*3/(3+1) ∧
    trial.f (11/16) = 17/16 := by
  norm_num [trial]

def clipAt (z x : ℝ) := min x z

theorem clip_cont (z : ℝ) : Continuous (clipAt z) := by unfold clipAt; fun_prop

theorem clip_value {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    supply 1 2 (clipAt z) = Beta.capped z 5 2 :=
  capped_mass 1 2 hz

def test : ℝ → ℝ :=
  ((161:ℝ)/80) • clipAt (17/644) + ((1:ℝ)/20) • (fun x : ℝ => x) +
    ((15:ℝ)/16) • clipAt (1/20)

theorem test_cont : Continuous test :=
  (((clip_cont (17/644)).const_smul ((161:ℝ)/80)).add
    ((continuous_id : Continuous (fun x : ℝ => x)).const_smul ((1:ℝ)/20))).add
    ((clip_cont (1/20)).const_smul ((15:ℝ)/16))

theorem test_eq (x : ℝ) : trial.rowsAt (1/20) x (11/16) = test x := by
  rw [Profile.rowsAt,moments.2.2.2]
  simp only [test,Pi.add_apply,Pi.smul_apply,smul_eq_mul,clipAt,split,layer,Nat.cast_one]
  rcases le_total x (17/644) with h | h
  · rw [min_eq_left h,min_eq_left (show x ≤ 1/20 by linarith),
      min_eq_left (by linarith),min_eq_left (by linarith)]
    ring
  rw [min_eq_right h,min_eq_right (by linarith only [h] :
    (1/20)*(x*((1+2)*(11/16))+(1-x)*(17/16)) ≤ x*((1+2)*(11/16)))]
  rcases le_total x (1/20) with e | e
  · rw [min_eq_left e,min_eq_left (by linarith only [e])]
    ring
  · rw [min_eq_right e,min_eq_right (by linarith only [e])]
    ring

theorem shortfall :
    (3:ℝ)*Beta.capped (1/20) 4 2 - supply 1 2 test = 5227154733/430014874240000 := by
  have h := aggregate_id 1 1
  rw [← supplied,Nat.cast_one,show (1:ℕ)+1 = 2 by rfl] at h
  have a : Continuous (((161:ℝ)/80) • clipAt (17/644)) :=
    (clip_cont (17/644)).const_smul ((161:ℝ)/80)
  have b : Continuous (((1:ℝ)/20) • (fun x : ℝ => x)) :=
    (continuous_id : Continuous (fun x : ℝ => x)).const_smul ((1:ℝ)/20)
  have c : Continuous (((15:ℝ)/16) • clipAt (1/20)) :=
    (clip_cont (1/20)).const_smul ((15:ℝ)/16)
  have d : Continuous (((161:ℝ)/80) • clipAt (17/644) +
      ((1:ℝ)/20) • (fun x : ℝ => x)) := a.add b
  unfold test
  rw [supply_add 1 2 d c,supply_add 1 2 a b,
    supply_mul,supply_mul,supply_mul,h,
    clip_value (show (17:ℝ)/644 ∈ Icc 0 1 by constructor <;> norm_num),
    clip_value (show (1:ℝ)/20 ∈ Icc 0 1 by constructor <;> norm_num)]
  norm_num [Beta.capped]

theorem positive_debit : (5227154733:ℝ)/21500743712000 ≤ trial.debit 1 := by
  have h := supply_mono 1 2 (trial.floor_cont (1/20)) test_cont
    (fun x _ => (trial.floor_le (1/20) x (show (11:ℝ)/16 ∈ Icc 0 1 by
      constructor <;> norm_num)).trans (le_of_eq (test_eq x)))
  have e := trial.payment 1 (show (1:ℝ)/20 ∈ Icc 0 1 by constructor <;> norm_num)
  rw [Profile.gap,← supplied] at e
  norm_num only [Nat.cast_one,show 1+1+2 = (4:ℕ) by rfl,show 1+1 = (2:ℕ) by rfl] at e
  linarith only [e,h,shortfall]

theorem false_test : ¬ trial.sufficient 1 := by
  intro h
  linarith only [positive_debit,(trial.debit_zero 1).mpr h]

theorem shift (z : ℝ) (hz : 0 ≤ z) : z ≤ 7/64 + 262144*z^8 := by
  have a : 0 ≤ ((8*z-1)^2)*(7+6*(8*z)+5*(8*z)^2+4*(8*z)^3+3*(8*z)^4+
      2*(8*z)^5+(8*z)^6) := by positivity
  linarith only [a]

end
end Prophet58.Tilt
