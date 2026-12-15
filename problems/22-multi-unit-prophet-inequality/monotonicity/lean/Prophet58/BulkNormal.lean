import Prophet58.LogSandwich
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A slightly enlarged Gaussian density. A differential comparison
with a degree 35 polynomial verifies its range on [-4,4]. -/
namespace Prophet58.Bulk.Normal
noncomputable section
open Real Set

def height (t : ℝ) := 2/5*exp (-(t^2/2))
def point (t : ℝ) := (1:ℝ)/2 + ∫ u in (0:ℝ)..t, height u

theorem height_pos (t : ℝ) : 0 < height t := by unfold height;positivity

theorem height_bound (t : ℝ) : height t ≤ 2/5 :=
  mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num))))

theorem height_deriv (t : ℝ) : HasDerivAt height (-t*height t) t := by
  unfold height
  convert ((((hasDerivAt_pow 2 t).div_const 2).neg).exp.const_mul (2/5)) using 1
  norm_num
  ring

theorem height_cont : Continuous height := continuous_iff_continuousAt.mpr fun t => (height_deriv t).continuousAt

theorem point_deriv (t : ℝ) : HasDerivAt point (height t) t := by
  exact (intervalIntegral.integral_hasDerivAt_right (height_cont.intervalIntegrable 0 t)
    height_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
    height_cont.continuousAt).const_add (1/2)

theorem point_cont : Continuous point := continuous_iff_continuousAt.mpr fun t => (point_deriv t).continuousAt
theorem point_strict : StrictMono point := strictMono_of_deriv_pos fun t => by
  rw [(point_deriv t).deriv]
  exact height_pos t

def den : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*(n:ℝ)+3)*den n

def poly : ℕ → ℝ → ℝ
  | 0,t => t
  | n+1,t => poly n t+t^(2*n+3)/den (n+1)

theorem den_pos (n : ℕ) : 0 < den n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [den];positivity

theorem poly_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (poly n) (1+t*poly n t-t^(2*n+2)/den n) t := by
  induction n with
  | zero =>
    simp only [poly,den,mul_zero,zero_add,div_one,sq,add_sub_cancel_right]
    exact hasDerivAt_id' t
  | succ n ih =>
    change HasDerivAt (fun x => poly n x+x^(2*n+3)/den (n+1)) _ _
    have h := den_pos n
    convert ih.add ((hasDerivAt_pow (2*n+3) t).div_const (den (n+1))) using 1
    rw [poly,den,show 2*(n+1)+2=2*n+3+1 by omega, pow_succ t (2*n+3),
      show 2*n+3-1=2*n+2 by omega]
    push_cast
    field_simp
    ring

def remainder (n : ℕ) (x : ℝ) := point x-height x*poly n x

theorem remainder_mono (n : ℕ) : Monotone (remainder n) := by
  have d (x : ℝ) : HasDerivAt (remainder n) (height x*(x^(2*n+2)/den n)) x := by
    unfold remainder
    convert (point_deriv x).sub ((height_deriv x).mul (poly_deriv n x)) using 1
    ring
  apply monotone_of_deriv_nonneg (fun x => (d x).differentiableAt)
  intro x
  rw [(d x).deriv,show 2*n+2=(n+1)*2 by omega,pow_mul]
  exact mul_nonneg (height_pos x).le (div_nonneg (sq_nonneg _) (den_pos n).le)

theorem mass : 1/2 ≤ height 4*poly 17 4 := by
  have h : exp 8 ≤ 2982 := by
    rw [show (8:ℝ)=(8:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 8).trans (by norm_num)
  have s : (3732:ℝ) ≤ poly 17 4 := by norm_num [poly,den]
  have d : 2/5*(1/2982) ≤ height 4 := by
    rw [height,show (4:ℝ)^2/2=8 by norm_num,exp_neg,← one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (exp_pos _) h) (by norm_num)
  exact (by norm_num : (1:ℝ)/2 ≤ 2/5*(1/2982)*3732).trans
    (mul_le_mul d s (by norm_num) (height_pos _).le)

theorem endpoints : point (-4) ≤ 0 ∧ 1 ≤ point 4 := by
  have left := remainder_mono 17 (show (-4:ℝ) ≤ 0 by norm_num)
  have right := remainder_mono 17 (show (0:ℝ) ≤ 4 by norm_num)
  have a : height (-4) = height 4 := by unfold height; rw [neg_sq]
  have b : poly 17 (-4) = -poly 17 4 := by norm_num [poly,den]
  have c : remainder 17 0 = 1/2 := by norm_num [remainder,point,poly]
  rw [c,remainder,a,b] at left
  rw [c,remainder] at right
  constructor <;> linarith only [mass,left,right]

def inverse (x : ℝ) := Function.invFun point x

theorem represent {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    inverse x ∈ Icc (-4:ℝ) 4 ∧ point (inverse x)=x := by
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show (-4:ℝ) ≤ 4 by norm_num) point_cont.continuousOn
    (show x ∈ Icc (point (-4)) (point 4) from ⟨endpoints.1.trans hl,hu.trans endpoints.2⟩)
  rw [← e,inverse,Function.leftInverse_invFun point_strict.injective t]
  exact ⟨ht,rfl⟩

end
end Prophet58.Bulk.Normal
