import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LOCC.NodeScore

/-- The component of the score coming from the moving two-plane.
Here dot and area are the inner product and oriented area of x,y on that plane. -/
theorem plane_cancellation (t u s norm dot area residual : ℝ)
    (ht : t^2 = 1) (hrot : u^2 + s^2 = 1) :
    (t+u)*(s*(norm-dot)+(t-u)*area) -
      s*(2*t*residual+(t+u)*(norm-dot)+s*area) =
    -2*s*t*residual := by
  have : t^2-u^2-s^2 = 0 := by linarith
  nlinarith only [congrArg (fun z : ℝ => area*z) this]

/-- A nonzero skew compression detects the missing node eigenline condition. -/
theorem node_line (a x y v w : ℝ) (ha : a ≠ 0)
    (h : (-a*y)*v + (a*x)*w = 0) : x*w-y*v = 0 := by
  apply (mul_eq_zero.mp (_ : a*(x*w-y*v) = 0)).resolve_left ha
  linarith only [show a*(x*w-y*v) = (-a*y)*v + (a*x)*w by ring, h]

/-- For three unit axes, if the inner product of two pair sums is negative,
the squared norm of their total is strictly below one. -/
theorem strict_branch (d01 d02 d12 q t areaSq : ℝ) (harea : 0 < areaSq)
    (hpair : (1+d01+d02+d12)*areaSq = t*q) (hsign : t*q < 0) :
    3+2*(d01+d02+d12) < 1 := by
  have hp : (1+d01+d02+d12)*areaSq < 0 := hpair.trans_lt hsign
  have : 1+d01+d02+d12 < 0 := (mul_neg_iff.mp hp).resolve_left (by
    rintro ⟨_, h⟩
    linarith)
    |>.1
  linarith

/-- On the rotating plane, det(x-y, t*x-T*y) expands into two invariants. -/
theorem rotating_area (x₁ x₂ y₁ y₂ t u s : ℝ) :
    (x₁-y₁)*(t*x₂-(s*y₁+u*y₂)) -
      (x₂-y₂)*(t*x₁-(u*y₁-s*y₂)) =
    s*((y₁^2+y₂^2)-(x₁*y₁+x₂*y₂)) + (t-u)*(x₁*y₂-x₂*y₁) := by ring

/-- The scalar product expansion uses only equality of the full squared norms.
The variables collect norms and pairings of the E_t, E_{-t}, and moving blocks. -/
theorem score_expansion (t u s xE xF xG yE yF yG xyE xyG area : ℝ)
    (hn : xE+xF+xG = yE+yF+yG) :
    t*(xE-2*xyE+yE)+t*(xF-yF)
      + t*xG-(t+u)*xyG+s*area+u*yG =
    2*t*(yE-xyE)+(t+u)*(yG-xyG)+s*area := by
  nlinarith only [congrArg (fun z : ℝ => t*z) hn]

#print axioms rotating_area
#print axioms score_expansion
#print axioms plane_cancellation
#print axioms node_line
#print axioms strict_branch

end LOCC.NodeScore
