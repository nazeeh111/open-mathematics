import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Scalar logarithmic comparison in the two-inventory argument.
The proof works pointwise and avoids differentiation. -/

namespace Prophet58.Excess
open Real

theorem exp_negative_quadratic {y : ℝ} (hy : 0 ≤ y) :
    exp (-y) ≤ 1 - y + y^2/2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos y)]
  have h₁ : 0 ≤ 1 - y + y^2 / 2 := by nlinarith [sq_nonneg (y-1)]
  have h₂ := mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hy) h₁
  nlinarith only [h₂,sq_nonneg (y^2)]

/-- A lower bound for log(1-u) with the exact quadratic coefficient. -/
theorem trapezoid {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (x - 1/x)/2 ≤ log x := by
  have hy : 0 ≤ -log x := neg_nonneg.mpr (log_nonpos hx.le hx1)
  have h₁ := exp_negative_quadratic hy
  have h₂ := quadratic_le_exp_of_nonneg hy
  rw [neg_neg, exp_log hx] at h₁
  rw [exp_neg, exp_log hx, ← one_div] at h₂
  linarith

theorem odds {p x : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ 1/1000) :
    0 ≤ x/(1-x) + log (1-x) ∧
    x/(1-x) + log (1-x) ≤ 51/100*p*(x/(1-x)) := by
  have h : 0 < 1-x := by linarith
  let y := -log (1-x)
  have hy : 0 ≤ y := neg_nonneg.mpr (log_nonpos h.le (by linarith))
  have eq : exp y = 1 + x/(1-x) := by
    dsimp [y]
    rw [exp_neg, exp_log h]
    field_simp
  have lo := add_one_le_exp y
  rw [eq] at lo
  have hlo : y ≤ x/(1-x) := by linarith
  have small : x/(1-x) ≤ 1000/999*p := by
    rw [div_le_iff₀ h]
    nlinarith [mul_le_mul_of_nonneg_left hxp (show 0 ≤ p by linarith),
      mul_le_mul_of_nonneg_left hp (show 0 ≤ p by linarith)]
  have hyub : y ≤ 1/100 := by
    calc
      _ ≤ 1000/999*p := hlo.trans small
      _ ≤ 1000/999*(1/1000:ℝ) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ _ := by norm_num
  have b := Real.exp_bound' hy (hyub.trans (by norm_num)) (show 0 < 3 by decide)
  rw [eq] at b
  norm_num [Finset.sum_range_succ, Nat.factorial] at b
  have cub : y^3 ≤ (1/100:ℝ)*y^2 := by
    have e := mul_le_mul_of_nonneg_right (show y ≤ 1/100 by linarith) (sq_nonneg y)
    linarith
  have sq := mul_le_mul (hlo.trans small) hlo hy (by linarith)
  rw [show log (1-x) = -y by unfold y; rw [neg_neg]]
  constructor
  · linarith
  · have nn := mul_nonneg (show 0 ≤ p by linarith) (div_nonneg hx h.le)
    linarith

noncomputable def g (p u v : ℝ) := (1-p)*v/(1-v) + u*log (1-v)

theorem base {p u : ℝ} (hp : 0 ≤ p) (hpm : p ≤ 1/1000)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    u*(1-2*p+u^2/2) ≤ g p u u := by
  have h : 0 < 1-u := by linarith
  have h₁ : 0 ≤ u^3/2 + p*(1-2*u) := by
    by_cases h₂ : u ≤ 1/2
    · exact add_nonneg (by positivity) (mul_nonneg hp (by linarith))
    · have h₃ : (1/2:ℝ)^3 ≤ u^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
      nlinarith [mul_le_mul_of_nonneg_left hu1.le hp]
  unfold g
  have bound := mul_le_mul_of_nonneg_left (trapezoid h (by linarith)) hu
  apply le_trans _ (add_le_add_left bound ((1-p)*u/(1-u)))
  apply sub_nonneg.mp
  rw [show (1-p)*u/(1-u) + u*((1-u-1/(1-u))/2) - u*(1-2*p+u^2/2) =
        u*(u^3/2+p*(1-2*u))/(1-u) by field_simp [h.ne']; ring]
  exact div_nonneg (mul_nonneg hu h₁) h.le

theorem slope {p u v : ℝ} (hp : 0 ≤ p) (hpm : p ≤ 1/1000)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    (v-u)*(1-2*p)/(1-u) ≤ g p u v - g p u u := by
  have h : 0 < 1-u := by linarith
  have k : 0 < 1-v := by linarith
  have lin := log_le_sub_one_of_pos (div_pos h k)
  rw [log_div h.ne' k.ne'] at lin
  have rhs := mul_le_mul_of_nonneg_left lin hu
  unfold g
  have step :
      (v-u)*(1-2*p)/(1-u) ≤
      (1-p)*v/(1-v) - (1-p)*u/(1-u) - u*((1-u)/(1-v)-1) := by
    have coeff : 0 ≤ 1-p-u*(1-u)-(1-2*p)*(1-v) := by
      have h₁ := mul_le_mul_of_nonneg_left huv (show 0 ≤ 1-2*p by linarith)
      nlinarith [sq_nonneg (u-p),mul_le_mul_of_nonneg_left hpm hp]
    apply sub_nonneg.mp
    rw [show (1-p)*v/(1-v) - (1-p)*u/(1-u) - u*((1-u)/(1-v)-1) -
            (v-u)*(1-2*p)/(1-u) =
            (v-u)*(1-p-u*(1-u)-(1-2*p)*(1-v))/((1-u)*(1-v)) by
              field_simp [h.ne', k.ne']
              ring]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr huv) coeff) (mul_pos h k).le
  linarith only [rhs,step]

/-- Pointwise scalar estimate before the monotone left-sum bound. -/
theorem excess {p u z d : ℝ} (hp : 0 ≤ p) (hpm : p ≤ 1/1000)
    (hu : 0 ≤ u) (hu1 : u < 1) (hz : z < 1) (hd : 0 ≤ d)
    (hg : g p u z ≤ u*(1128/1000+d)) :
    max (z-u) 0 ≤ u*(1-u)/(1-2*p) * (max (13/100-u^2/2) 0+d) := by
  have h : 0 < 1-u := by linarith
  have k : 0 < 1-2*p := by linarith
  have hm : 0 ≤ max (13/100-u^2/2) 0+d := add_nonneg (le_max_right _ _) hd
  have pos := mul_nonneg (div_nonneg (mul_nonneg hu h.le) k.le) hm
  apply max_le _ pos
  by_cases huv : u ≤ z
  · have bound := slope hp hpm hu huv hz
    have low := base hp hpm hu hu1
    have ht := mul_le_mul_of_nonneg_left (le_max_left (13/100-u^2/2) 0) hu
    have aux : (z-u)*(1-2*p)/(1-u) ≤ u*(max (13/100-u^2/2) 0+d) := by
      linarith only [hg,bound,low,ht,mul_le_mul_of_nonneg_left hpm hu]
    rw [div_le_iff₀ h] at aux
    rw [div_mul_eq_mul_div, le_div_iff₀ k]
    linarith only [aux]
  · exact le_trans (by linarith : z-u ≤ 0) pos

#print axioms exp_negative_quadratic
#print axioms trapezoid
#print axioms odds
#print axioms base
#print axioms slope
#print axioms excess
end Prophet58.Excess

