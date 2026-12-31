import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra behind the dimension bound for zonotopes.
The chord identities, the quadratic variance estimate and the tiling
are analytic or geometric inputs proved or cited in the paper. -/

namespace Slicing.Surplus

noncomputable section
def D : ℝ := 3/71
def g : ℝ := 68/71
def K : ℝ := 549/100

/-- The centered third moment bound from the nonnegative polynomial test. -/
theorem width_third (z w : ℝ)
    (test : 0 ≤ w + D*z - 2*(z/D)*z + D*(z/D)^2) :
    z^2/D - D*z ≤ w := by
  unfold D at *
  linarith only [test]

/-- The log determinant second derivative at stationarity. Here
N is the squared matrix norm of H plus twice the squared length of L. -/
theorem second_identity (t u z m l N : ℝ)
    (hu : u*(1+z)=1-t) (hl : l=3*t-m) :
    6*u+3-2*l-N-(3-l)^2 =
      (6-8*t)*t-6*u*z-4*(1-t)*m-(N+(m-t)^2) := by
  rw [hl]
  linarith only [hu]

/-- An affine estimate for the term involving the third moment. -/
private theorem lower (u t z a : ℝ)
    (hu : 0 ≤ u) (hu1 : u*(1+z)=1-t)
    (hz : 0 ≤ z) (hz' : z ≤ D^2)
    (ht : 0 ≤ t) (ha : a = 2-D+z/D) :
    ((6-8*t)*a-6)*u ≥ 6*g+(6/D-6)*z-22*t := by
  have hu2 : u ≤ 1 := by linarith only [hu1,ht,mul_nonneg hu hz]
  have hu3 : 1-t-z ≤ u := by
    linarith only [hu1,mul_le_mul_of_nonneg_right hu2 hz]
  have hapos : 0 ≤ 6*a-6 := by
    unfold D at ha
    linarith only [ha,hz]
  have ha2 : a ≤ 2 := by
    unfold D at hz' ha
    linarith only [ha,hz']
  have hau : a*u ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_right ha2 hu,hu2]
  have h1 := mul_le_mul_of_nonneg_left hu3 hapos
  have h2 := mul_le_mul_of_nonneg_left hau ht
  have h3 := mul_le_mul_of_nonneg_right ha2 (add_nonneg ht hz)
  unfold D g at *
  linarith only [h1,h2,h3,ha]

/-- Positive curvature excludes a nonconstant, sufficiently long
summand at a local maximum when t ≤ 2/5. All constants are rational.
The symbol F is the second derivative and v is the squared norm of Δ. -/
theorem positive_curvature (u t z a m v F : ℝ)
    (hu : 0 ≤ u) (hu1 : u*(1+z)=1-t)
    (hz : 0 < z) (hz' : z ≤ D^2)
    (ht : 0 ≤ t) (ht' : t ≤ 2/5)
    (ha : a = 2-D+z/D) (hm : 0 ≤ m)
    (h0 : g*m ≤ t-u*a*z) (hvar : v ≤ K*z/g)
    (hF : F=(6-8*t)*t-6*u*z-4*(1-t)*m-v) :
    0 < F := by
  have hg : 0 < g := by norm_num [g]
  have hi : 0 ≤ t-u*a*z := le_trans (mul_nonneg hg.le hm) h0
  have ha2 : a ≤ 2 := by
    unfold D at hz' ha
    linarith only [ha,hz']
  have hu2 : u ≤ 1 := by linarith only [hu1,ht,mul_nonneg hu hz.le]
  have hau : u*a ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left ha2 hu,hu2]
  have al : 22*z ≤ 6-8*t-4*(1-t)/g := by
    unfold D at hz'
    unfold g
    linarith only [hz',ht']
  have c1 := mul_le_mul_of_nonneg_right al hi
  have c2 := mul_le_mul_of_nonneg_left h0
    (show 0 ≤ 4*(1-t)/g from div_nonneg (by linarith only [ht']) hg.le)
  have c3 := mul_le_mul_of_nonneg_right (lower u t z a hu hu1 hz.le hz' ht ha) hz.le
  have c4 := mul_le_mul_of_nonneg_right hau (sq_nonneg z)
  have hpos : 0 < (6*g-K/g)*z := mul_pos (by norm_num [g,K]) hz
  unfold g K D at *
  linarith only [c1,c2,c3,c4,hvar,hF,hpos,sq_nonneg z]

/-- Compressing the covariance away from the large deletion fractions
gives the strict bound on the residual dimension. G and B count the
two classes, j is the surplus and v their small deletion mass. -/
theorem dimension_bound (d G B j v : ℝ)
    (hj : 0 < j) (hn : d+j=G+B) (hv : 0 ≤ v)
    (hcount : B*D ≤ j-v) (strict : 0 < B → B*D < j-v)
    (trace : d-B ≤ G/4+3*v/g) :
    d < 24*j := by
  unfold D g at *
  by_cases h : 0 < B
  · linarith only [strict h,trace,hv,hn]
  · linarith only [h,hcount,hj,trace,hn]

#print axioms width_third
#print axioms second_identity
#print axioms positive_curvature
#print axioms dimension_bound
end
end Slicing.Surplus
