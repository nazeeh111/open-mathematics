import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Prophet58.Margin

/-- One slot at one step. The inequality is the exact convexity
inequality on the short pair of prices, with their call values denoted
by g and f. h and d are the successive meshes. -/
theorem interpolation (g f v c h d i : ℝ)
    (mesh : h - d = h*d) (hd : 0 ≤ d)
    (convex : c ≤ (1-i*d)*g + i*d*f) :
    i*h*d^2*(f-g) ≤
    (v+h*g-(i+1)*h*d*g)-(v-i*h*d*f)-d*c := by
  have a := mul_le_mul_of_nonneg_left convex hd
  have b := congrArg (fun x : ℝ => x*g) mesh
  have e := congrArg (fun x : ℝ => i*d*(f-g)*x) mesh
  dsimp at b e
  linarith only [a,b,e]

theorem propagate (p x y l m e b : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hx : l ≤ x) (hy : m ≤ y)
    (he : b ≤ e) :
    (1-p)*l+p*m+b ≤ x-p*(x-y)+e := by
  linarith only [he, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left hy hp]

/-- Excess loss budget used in converting the control table. -/
theorem grid_loss (h : ℝ) (hh : h ≤ 1/14000) :
    89/1000 < 13/100 - 460*h - 2/100/(27/10) := by linarith

/-- Arithmetic of the last two comparisons. The inputs are numerical
bounds on scalars. No probability model is encoded here. -/
theorem final_margin (h p σ S I : ℝ)
    (hh : h ≤ 1/14000) (hp : 0 ≤ p) (hp' : p ≤ 1/1000)
    (hσ : 162/1000 ≤ σ) (hS : S ≤ 8/10) (hI : I ≤ 461/1000) :
    7/1000 < (52/1000 - 5*p/(1-3*p))*σ - 66/100*h - 51/100*p*S ∧
    2/1000 < (1-71/10*p)*(7/1000-h) - 775/100*p*I := by
  have pos : 0 < 1-3*p := by linarith
  have h1 : 5*p/(1-3*p) ≤ 502/100000 := by
    rw [div_le_iff₀ pos]
    linarith
  constructor
  · have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ σ by linarith)
    have h3 := mul_le_mul_of_nonneg_left hS hp
    linarith
  · have h2 := mul_le_mul_of_nonneg_left hI hp
    have h3 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-71/10*p by linarith)
    linarith

#print axioms interpolation
#print axioms propagate
#print axioms grid_loss
#print axioms final_margin
end Prophet58.Margin
