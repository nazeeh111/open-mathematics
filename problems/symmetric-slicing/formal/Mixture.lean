import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! A scalar normalization and averaged second variation.
The interval coordinate is t, and z is the centered potential multiplied
by the step size. No assumptions on a convex body or conjectured sign
are needed for these real-variable statements. -/
namespace Slicing.Mixture
open Set MeasureTheory Real
noncomputable section

def width (z t : ℝ) := max (1 - (1-t)*z) 0
def normalizer (z : ℝ) := if z ≤ 1 then 1 else exp (z-1) / z
def kernel (z t : ℝ) := exp (t*z) * width z t

theorem normalizer_pos (z : ℝ) : 0 < normalizer z := by
  unfold normalizer
  split
  · exact one_pos
  · have : 0 < z := by linarith
    positivity

private theorem plain (z a : ℝ) :
    (∫ t in a..(1:ℝ), exp (t*z) * (1-(1-t)*z)) =
      (1-a)*exp (a*z) := by
  have calc1 (x : ℝ) (_hx : x ∈ uIcc a 1) :
      HasDerivAt (fun t : ℝ => (t-1)*exp (t*z))
        (exp (x*z)*(1-(1-x)*z)) x := by
    have e := ((hasDerivAt_id' x).sub_const 1).mul
                        (((hasDerivAt_id' x).mul_const z).exp)
    refine e.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt calc1
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The piecewise formula includes the entire deleted upper tail. -/
theorem normalization (z : ℝ) :
    (∫ t in (0:ℝ)..1, kernel z t) = normalizer z := by
  by_cases hz : z ≤ 1
  · have he : (∫ t in (0:ℝ)..1, kernel z t) =
        (∫ t in (0:ℝ)..1, exp (t*z)*(1-(1-t)*z)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2)
      unfold kernel width
      rw [max_eq_left (by linarith only [ht.1,h] : 0 ≤ 1-(1-t)*z)]
    rw [he, plain, normalizer, if_pos hz]
    simp
  have hp : 0 < z := by linarith
  let a := 1-1/z
  have ha : a*z = z-1 := by
    unfold a
    field_simp
  have ha0 : 0 ≤ a := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hz,ha]
  have ha1 : a ≤ 1 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [ha]
  have hc : Continuous (kernel z) := by unfold kernel width; fun_prop
  have hl : (∫ t in (0:ℝ)..a, kernel z t) = (∫ _t in (0:ℝ)..a, (0:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha0] at ht
    have h := mul_le_mul_of_nonneg_right ht.2 hp.le
    unfold kernel width
    rw [max_eq_right (by linarith only [h,ha] : 1-(1-t)*z ≤ 0), mul_zero]
  have hr : (∫ t in a..(1:ℝ), kernel z t) =
      (∫ t in a..(1:ℝ), exp (t*z)*(1-(1-t)*z)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha1] at ht
    have h := mul_le_mul_of_nonneg_right ht.1 hp.le
    unfold kernel width
    rw [max_eq_left (by linarith only [h,ha] : 0 ≤ 1-(1-t)*z)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a 1),hl,intervalIntegral.integral_const, smul_zero,
    zero_add,hr,plain,normalizer,if_neg hz,ha]
  unfold a
  ring

theorem preserves_mass (z : ℝ) :
    (∫ t in (0:ℝ)..1, kernel z t / normalizer z) = 1 := by
  rw [intervalIntegral.integral_div,normalization,div_self (normalizer_pos z).ne']

def quadratic (v m t : ℝ) :=
  v * (t*(2*t-1) + (t^2/2-3*t*(1-t)+3*(1-t)^2)/2 -
    3*(t^2/2-t*(1-t))/2) - m*(2*t-1)^2/4

/-- The integrated coefficient of the second-order term.
v denotes the varentropy, m the squared Frobenius norm of the
covariance of xxᵀ with the information. -/
theorem averaged (v m : ℝ) :
    (∫ t in (0:ℝ)..1, quadratic v m t) = (6*v-m)/12 := by
  let f := fun t : ℝ => v*(t^3-2*t^2+3*t/2)-m*((2*t-1)^3+1)/24
  have h (x : ℝ) (_hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (quadratic v m x) x := by
    have a := hasDerivAt_id' x
    have b := (((a.pow 3).sub ((a.pow 2).const_mul 2)).add
      ((a.const_mul 3).div_const 2)).const_mul v
    have c := ((((((a.const_mul 2).sub_const 1).pow 3).add_const 1).const_mul m).div_const 24)
    unfold f quadratic
    refine (b.sub c).congr_deriv ?_
    push_cast
    ring
  have c : Continuous (quadratic v m) := by unfold quadratic; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (c.intervalIntegrable _ _)]
  unfold f
  ring

theorem strict_gain (v m : ℝ) (hv : 0 < v) (hm : m ≤ 549/100*v) :
    v/25 < (∫ t in (0:ℝ)..1, quadratic v m t) := by
  rw [averaged]
  linarith

#print axioms normalizer_pos
#print axioms normalization
#print axioms preserves_mass
#print axioms averaged
#print axioms strict_gain
end
end Slicing.Mixture
