import Prophet58.BulkGaussian
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! One-sided Taylor comparisons on a closed unit segment.
The derivative hypotheses are local to that segment. -/
namespace Prophet58.Heat
noncomputable section
open Real Set

theorem order {f g : ℝ → ℝ} (d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (n : ∀ t ∈ Icc (0:ℝ) 1, g t ≤ 0) : f 1 ≤ f 0 := by
  have m : AntitoneOn f (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t h => (d t h).continuousAt.continuousWithinAt
    · exact fun t h => (d t (interior_subset h)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(d t (interior_subset ht)).deriv]
    exact n t (interior_subset ht)
  exact m (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

def deriv (f g : ℝ → ℝ) := ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t

variable {f g j l r : ℝ → ℝ} {B : ℝ}

theorem upper2 (a : deriv f g) (b : deriv g j)
    (u : ∀ t ∈ Icc (0:ℝ) 1, j t ≤ B) : f 1 ≤ f 0 + g 0 + B/2 := by
  let A := fun t : ℝ => f t+(1-t)*g t+(1-t)^2*(B/2)
  have d : deriv A (fun t => (1-t)*(j t-B)) := by
    intro t ht
    have e := (hasDerivAt_id' t).const_sub 1
    convert ((a t ht).add (e.mul (b t ht))).add ((e.pow 2).mul_const (B/2)) using 1
    norm_num
    ring
  have h := order d (fun t ht => mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr ht.2) (sub_nonpos.mpr (u t ht)))
  simpa [A] using h

theorem lower2 (a : deriv f g) (b : deriv g j)
    (u : ∀ t ∈ Icc (0:ℝ) 1, -B ≤ j t) : f 0 + g 0 - B/2 ≤ f 1 := by
  have v := upper2 (f := fun t => -f t) (g := fun t => -g t)
    (j := fun t => -j t) (B := B)
    (fun t ht => (a t ht).neg) (fun t ht => (b t ht).neg)
    (fun t ht => by change -j t ≤ B;linarith only [u t ht])
  linarith only [v]

theorem upper4 (a : deriv f g) (b : deriv g j) (c : deriv j l) (d : deriv l r)
    (u : ∀ t ∈ Icc (0:ℝ) 1, r t ≤ B) :
    f 1 ≤ f 0+g 0+j 0/2+l 0/6+B/24 := by
  let A := fun t : ℝ =>
    f t+(1-t)*g t+(1-t)^2*(j t/2)+(1-t)^3*(l t/6)+(1-t)^4*(B/24)
  have da : deriv A (fun t => (1-t)^3*((r t-B)/6)) := by
    intro t ht
    have e := (hasDerivAt_id' t).const_sub 1
    have h := ((a t ht).add (e.mul (b t ht))).add ((e.pow 2).mul ((c t ht).div_const 2))
    convert (h.add ((e.pow 3).mul ((d t ht).div_const 6))).add
      ((e.pow 4).mul_const (B/24)) using 1
    norm_num
    ring
  have h := order da (fun t ht => mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg (sub_nonneg.mpr ht.2) 3) (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (u t ht)) (by norm_num)))
  simpa [A] using h

end
end Prophet58.Heat
