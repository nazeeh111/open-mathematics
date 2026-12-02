import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace EdgeMoments

variable {ι : Type*}

/-- Translation in the argument of a linear coordinate adds a constant.
The weighted quadratic moment is unchanged if the mass and both first
moments vanish. No other property of the coordinates is required. -/
theorem quadratic_translation (s : Finset ι) (w x y : ι → ZMod 2) (a b : ZMod 2)
    (mass : ∑ i ∈ s, w i = 0)
    (mx : ∑ i ∈ s, w i * x i = 0) (my : ∑ i ∈ s, w i * y i = 0) :
    (∑ i ∈ s, w i * ((x i+a)*(y i+b))) = ∑ i ∈ s, w i * (x i*y i) := by
  calc
    _ = ∑ i ∈ s, (w i * (x i*y i) + b*(w i*x i) + a*(w i*y i) + (a*b)*w i) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mx, my, mass, mul_zero, add_zero]

/-- Cubic translation has seven additional terms, all controlled by the
mass, three first moments, and three pair moments. Coordinates may repeat. -/
theorem cubic_translation (s : Finset ι) (w x y z : ι → ZMod 2) (a b c : ZMod 2)
    (mass : ∑ i ∈ s, w i = 0)
    (mx : ∑ i ∈ s, w i * x i = 0) (my : ∑ i ∈ s, w i * y i = 0)
    (mz : ∑ i ∈ s, w i * z i = 0)
    (mxy : ∑ i ∈ s, w i * (x i*y i) = 0) (mxz : ∑ i ∈ s, w i * (x i*z i) = 0)
    (myz : ∑ i ∈ s, w i * (y i*z i) = 0) :
    (∑ i ∈ s, w i * ((x i+a)*(y i+b)*(z i+c))) = ∑ i ∈ s, w i * (x i*y i*z i) := by
  calc
    _ = ∑ i ∈ s, (w i * (x i*y i*z i) + c*(w i*(x i*y i)) +
          b*(w i*(x i*z i)) + a*(w i*(y i*z i)) + (b*c)*(w i*x i) +
          (a*c)*(w i*y i) + (a*b)*(w i*z i) + (a*b*c)*w i) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mxy, mxz, myz, mx, my, mz, mass,
        mul_zero, add_zero]

#print axioms quadratic_translation
#print axioms cubic_translation
end EdgeMoments
