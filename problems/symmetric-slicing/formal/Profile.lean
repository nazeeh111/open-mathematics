import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Rényi cutoff contradiction and the crossing barrier.
The probability identities, the ODEs and their endpoint asymptotics
are inputs. The comparison on the full open half-line is deduced. -/

noncomputable section
open Set Filter Topology
namespace Slicing.Profile

/-- The two inequalities from the linear density variation and the
size-biased covariance comparison imply negative endpoint curvature.
V is p² times the variance in the normalized power law and t = bP. -/
theorem cutoff (p d x v τ y yp j t V A β : ℝ) (hβ : 0 < β)
    (hp : 1 < p) (hd : 0 < d) (hx : 0 < x) (hv : 0 < v)
    (hτ : 0 < τ) (hy : 0 < y) (hyp : y ≤ yp) (ht : 0 ≤ t)
    (hA : d*A = (p-1)*x*d + β*(1+x))
    (support : v ≤ j*y)
    (density : d*V ≤ ((p-1)*d + β*p)*v^2)
    (bias : p*τ*v*yp ≤ x*V) :
    τ*y - A*v + t*(τ - A*j) < 0 := by
  have hp' : 0 < p := by linarith
  have ha : 0 < A := by
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [mul_zero, hA]
    have : 0 < p-1 := sub_pos.mpr hp
    positivity
  have h1 := mul_le_mul_of_nonneg_left density hx.le
  have h2 := mul_le_mul_of_nonneg_right bias hd.le
  have h3 : x*((p-1)*d+β*p) < p*d*A := by
    have h4 := mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hp)) hx) hd
    linarith only [mul_pos hβ hp',h4,congrArg (fun a : ℝ => p*a) hA]
  have h5 : τ*yp < A*v := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p*d*v by positivity)
    linarith only [h1,h2,mul_lt_mul_of_pos_right h3 (sq_pos_of_pos hv)]
  have h6 : τ*y < A*v := (mul_le_mul_of_nonneg_left hyp hτ.le).trans_lt h5
  have h7 : τ < A*j := by
    apply lt_of_mul_lt_mul_right _ hy.le
    linarith only [h6,mul_le_mul_of_nonneg_left support ha.le]
  exact add_neg_of_neg_of_nonpos (sub_neg.mpr h6)
    (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr h7.le))

/-- If each zero has negative derivative, positivity far to the right
forces positivity on the whole interval. -/
theorem downward (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (fc : ContinuousOn f (Icc a b)) (fb : 0 < f b)
    (crossing : ∀ x ∈ Icc a b, f x = 0 → ∃ r : ℝ, HasDerivAt f r x ∧ r < 0) :
    0 < f a := by
  by_contra! hn
  obtain ⟨w,hw,hw0⟩ := intermediate_value_Icc hab.le fc
    (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨hn,fb.le⟩)
  let Z := {x : Icc a b | f x = 0}
  have hz : IsClosed Z := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp fc)
    continuous_const
  have nh : Z.Nonempty := ⟨⟨w,hw⟩,hw0⟩
  obtain ⟨x,hx,hmax⟩ := hz.isCompact.exists_isMaxOn nh
    (continuous_subtype_val.continuousOn)
  have xe : f (x : ℝ) = 0 := hx
  have xb : (x : ℝ) < b := lt_of_le_of_ne x.property.2 (by
    intro h
    rw [h] at xe
    exact fb.ne' xe)
  obtain ⟨r,hr,hneg⟩ := crossing x x.property xe
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hr).2
  obtain ⟨y,hy,hsy⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT xb)).and
    (ht.eventually (gt_mem_nhds hneg))).exists
  rw [slope_def_field, xe, sub_zero] at hsy
  have fy : f y < 0 := by
    by_contra! h
    exact (not_lt_of_ge (div_nonneg h (sub_pos.mpr hy.1).le)) hsy
  have ay := x.property.1.trans hy.1.le
  obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc hy.2.le
    (fc.mono (Icc_subset_Icc_left ay)) (show (0:ℝ) ∈ Icc (f y) (f b) from ⟨fy.le,fb.le⟩)
  have hz' : z ∈ Icc a b := ⟨ay.trans hz.1,hz.2⟩
  have hz'' : (⟨z,hz'⟩ : Icc a b) ∈ Z := hz0
  exact (not_le_of_gt (hy.1.trans_le hz.1)) (hmax hz'')

private theorem root_sign (d β x y r : ℝ) (hx : 0 < x)
    (hy : 0 < y) (hn : 0 < d+β)
    (hy' : r*y ≤ 1+y) (h : (d+β)*y^2 = x*(1+x+(2-β)*y)) :
    2*(d+β)*y*((1+y)*(r*y-(1+y))) -
    ((r*x*(1+y)-(1-x)*(β*x+(d+β)*y))*(1+x+(2-β)*y) +
      x*((r*x*(1+y)-(1-x)*(β*x+(d+β)*y))+(2-β)*((1+y)*(r*y-(1+y))))) < 0 := by
  have h0 : 0 < 1+x+(2-β)*y := by
    apply pos_of_mul_pos_right _ hx.le
    rw [← h]
    positivity
  have h1 : 0 < 1+2*x+(2-β)*y := by linarith only [hx,h0]
  have h2 : 0 ≤ x*(1+y)*(1+y-r*y) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hy')
  have h3 : 0 < (1+2*x+(2-β)*y)*x*(x+y)^2 := by positivity
  apply lt_of_mul_lt_mul_left _ hy.le
  have eq := congrArg
    (fun t : ℝ => (2*(1+y)*(r*y-(1+y)) + (1+2*x+(2-β)*y)*(1-x))*t) h
  linarith only [eq,h2,h3]

/-- A comparison for the two radius ratios X,Y. Time has been rescaled
by H/d = c and r = d P / H, as in the proof of the radial lemma. -/
theorem barrier (d β : ℝ) (hn : 0 < d+β) (X Y c r : ℝ → ℝ)
    (pos : ∀ b, 0 < b → 0 < X b ∧ 0 < Y b ∧ 0 < c b)
    (down : ∀ b, 0 < b → r b * Y b ≤ 1+Y b)
    (dx : ∀ b, 0 < b → HasDerivAt X
      (c b*(r b * X b*(1+Y b)-(1-X b)*(β*X b+(d+β)*Y b))) b)
    (dy : ∀ b, 0 < b → HasDerivAt Y
      (c b*((1+Y b)*(r b*Y b-(1+Y b)))) b)
    (tail : ∀ a : ℝ, ∃ b, a < b ∧ X b*(1+X b+(2-β)*Y b) < (d+β)*(Y b)^2) :
    ∀ a, 0 < a → X a*(1+X a+(2-β)*Y a) < (d+β)*(Y a)^2 := by
  intro a ha
  obtain ⟨b,hab,hb⟩ := tail a
  let f : ℝ → ℝ := fun s => (d+β)*(Y s)^2 - X s*(1+X s+(2-β)*Y s)
  have calculus (s : ℝ) (hs : 0 < s) := (((dy s hs).pow 2).const_mul (d+β)).sub
    ((dx s hs).mul (((dx s hs).const_add 1).add ((dy s hs).const_mul (2-β))))
  have cf : ContinuousOn f (Icc a b) := by
    intro x hx
    exact (calculus x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  apply sub_pos.mp
  apply downward f hab cf (sub_pos.mpr hb)
  intro s hs he
  have hp := ha.trans_le hs.1
  refine ⟨_, calculus s hp, ?_⟩
  have el := root_sign d β (X s) (Y s) (r s) (pos s hp).1 (pos s hp).2.1 hn
    (down s hp) (sub_eq_zero.mp he)
  have en := mul_neg_of_pos_of_neg (pos s hp).2.2 el
  push_cast
  simp only [Pi.add_apply]
  linarith only [en]

/-- The endpoint expression after using both integration identities.
Here t=bP, q=Rh, x=(1−τ)/(p−1) and l=p−1.
It is the cap curvature multiplied by a positive factor. -/
theorem endpoint_identity (d x y q l t j R τ A v β : ℝ)
    (hR : R = d-q+t+y) (hv : v = d-q*(1+x)-t*j)
    (hτ : τ = 1-l*x) (hA : d*A = d*l*x+β*(1+x)) :
    d*(R*τ-d-β-β*x+q*(1+l*x^2))+β*q*(1+x)^2 =
      d*(τ*y-A*v+t*(τ-A*j)) := by
  rw [hR,hv,hτ]
  calc
    _ = d*((1-l*x)*y+t*(1-l*x))-(d*l*x+β*(1+x))*(d-q*(1+x)) := by ring
    _ = _ := by rw [← hA]; ring

/-- Direct differentiation of the ratio with denominators cleared.
The variables a and e are a and η in the paper.
A, B, C are d times a′, Q′/Q, D′ and u is d a (log(g/D))′. -/
theorem ratio_identity (d β a e D J P Q A B C u : ℝ)
    (ha : a = D+e)
    (hA : A = -(a+J)^2-d*J*e+d*P*Q*a)
    (hB : B = β*a)
    (hC : C = d*P*Q*D-(d+β)*J*e)
    (hu : D*u = D*(a*B+A)-a*C) :
    D*u = D*((β-1)*a^2-J^2-2*J*D-(2-β)*J*e)+(d+β)*J*e^2 := by
  rw [hu,hA,hB,hC,ha]
  ring

/-- The algebraic consequence of the barrier in the logarithmic derivative
test. In the radial application e is η and u is d a (log(g/D))′. -/
theorem derivative_sign (d β a D J e u : ℝ)
    (hD : 0 < D) (hJ : 0 < J)
    (h : D*(J+2*D+(2-β)*e) < (d+β)*e^2)
    (identity : D*u = D*((β-1)*a^2-J^2-2*J*D-(2-β)*J*e)+(d+β)*J*e^2) :
    (β-1)*a^2 < u := by
  apply lt_of_mul_lt_mul_left _ hD.le
  linarith only [identity,mul_lt_mul_of_pos_left h hJ]

#print axioms endpoint_identity
#print axioms ratio_identity
#print axioms derivative_sign
#print axioms cutoff
#print axioms downward
#print axioms barrier
end Slicing.Profile
