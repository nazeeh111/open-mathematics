import Direct.BandPolynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Sixth-root evaluations and finite separation witnesses for mixed threshold gates. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 2000000

/-- The input domain for complex tests. It also contains 0 and 1. -/
def safe (a : ℂ) : Prop := ‖a‖ ≤ 1 ∧ ‖1-a‖ ≤ 1

theorem safe_zero : safe 0 := by simp [safe]
theorem safe_one : safe 1 := by simp [safe]

theorem safe_flip {a : ℂ} (h : safe a) : safe (1-a) :=
  ⟨h.2, by simpa only [sub_sub_cancel] using h.1⟩

def tip : ℂ := ⟨1/2,Real.sqrt 3/2⟩

theorem root_three : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)

theorem unit_tip : ‖tip‖ = 1 := by
  rw [Complex.norm_def,Complex.normSq_apply]
  have a : tip.re * tip.re + tip.im * tip.im = 1 := by
    simp only [tip]
    nlinarith [root_three]
  rw [a, Real.sqrt_one]

theorem flip_tip : ‖1-tip‖ = 1 := by
  rw [Complex.norm_def,Complex.normSq_apply]
  have a : (1-tip).re * (1-tip).re + (1-tip).im * (1-tip).im = 1 := by
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,tip]
    nlinarith [root_three]
  rw [a,Real.sqrt_one]

theorem tip_safe : safe tip := ⟨unit_tip.le,flip_tip.le⟩

theorem tip_eq : tip^2 = tip - 1 := by
  apply Complex.ext
  · simp only [sq,Complex.mul_re,Complex.sub_re,Complex.one_re,tip]
    nlinarith [root_three]
  simp only [sq,Complex.mul_im,Complex.sub_im,Complex.one_im,tip]
  ring

theorem tip_gap : ‖tip-(1-tip)‖^2 = 3 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,tip]
  nlinarith [root_three]

theorem tip_cost : ‖1-tip^2‖^2 = 3 := by
  rw [tip_eq,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,tip]
  nlinarith [root_three]

theorem gap_switch :
    ‖tip * (1-(1-tip)^2) - (1-tip) * (1-tip^2)‖^2 = 4 * 3 := by
  have e : tip * (1-(1-tip)^2) - (1-tip) * (1-tip^2) =
      2*(tip-(1-tip)) := by
    apply sub_eq_zero.mp
    trans (1-2*tip)*(tip^2-(tip-1))
    · ring
    rw [tip_eq,sub_self,mul_zero]
  rw [e,norm_mul,mul_pow,tip_gap]
  norm_num

theorem gap_majority :
    ‖(3*tip^2-2*tip^3) - (3*(1-tip)^2-2*(1-tip)^3)‖^2 = 9 * 3 := by
  have e : (3*tip^2-2*tip^3) - (3*(1-tip)^2-2*(1-tip)^3) =
      3*(tip-(1-tip)) := by
    apply sub_eq_zero.mp
    trans (2-4*tip)*(tip^2-(tip-1))
    · ring
    rw [tip_eq,sub_self,mul_zero]
  rw [e,norm_mul,mul_pow,tip_gap]
  norm_num

end Direct.Fan
