import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Prophet58.Tail

/-- Per-slot step of the adjacent interpolation. g and f are current
and previous call values, h the old mesh and d the new mesh. -/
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

/-- Nonnegative Bellman propagation of earlier local errors. -/
theorem propagate (p x y l m e b : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hx : l ≤ x) (hy : m ≤ y)
    (he : b ≤ e) :
    (1-p)*l+p*m+b ≤ x-p*(x-y)+e := by
  linarith only [he, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left hy hp]

/-- Weighted integrand identity after clearing denominators. -/
theorem log_density (a w p q t v : ℝ) :
    w * ((w-a)*p*t + a*q*(v-t)) =
    (w*t + a*(v-t)) * ((w-a)*p) + a*(v-t)*(w*q-(w-a)*p) := by
  ring

/-- Eliminate the escape and cross terms from the signed comparison. -/
theorem cancellation (s r a c e p : ℝ) (mass : s+a=2*(1-r)+e) :
    c*(1-s) + 2*(s-c*r) - (s+2*p-a-c*(1-a)) - e*(1-c)
       = s+a-2*p-e := by
  have h := congrArg (fun x : ℝ => c*x) mass
  dsimp at h
  linarith only [h]

/-- The two finite error estimates and weighted bound imply a strict margin.
X and Y denote the scaled online and normalized prophet drops respectively. -/
theorem margin (R J X Y s a p : ℝ)
    (online : J-75*p ≤ X)
    (offline : 2*Y ≤ R-s-a+80*p)
    (weighted : R-2*J ≤ s+a-13/1000*s)
    (survival : 161/1000 ≤ s) (small : p ≤ 4/1000000) :
    1/10000 < X-Y := by
  linarith

#print axioms interpolation
#print axioms propagate
#print axioms log_density
#print axioms cancellation
#print axioms margin
end Prophet58.Tail
