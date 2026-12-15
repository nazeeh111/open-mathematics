import ScoreGram

/-!
The real interval comparison for the score rule in modules.
The squared spectral term and the linear error share the same constant.
-/
namespace Adam.Score
noncomputable section

def errorBound (x y z q w t : ℝ) : ℝ :=
  (2*t + (x+y+z) + (q+w) - ((x+y+z)-(q+w))^2)/16

theorem interval_bound (x y z q w t u : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hp : x+q ≤ t) (hs : y ≤ t) (hu : z+w ≤ 1-2*t) (ht : t+w ≤ 1/2)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    u^2 * (objective x y z q w t - errorBound x y z q w t) +
      u * errorBound x y z q w t ≤ u * (497/1000) := by
  have key := three_levels x y z q w t hx hy hz hq hw hp hs hu ht
  have e : errorBound x y z q w t ≤ 497/1000 := by
    unfold errorBound
    linarith [sq_nonneg ((x+y+z)-(q+w))]
  have hu₂ : 0 ≤ u-u^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left key (sq_nonneg u),
    mul_le_mul_of_nonneg_left e hu₂]

theorem rounded_margin (theta z : ℝ) (ht : 499/500 ≤ theta)
    (hz : z ≤ (497/1000)*theta + (11/10)*(1-theta)) :
    397/250000 ≤ theta-2*z := by
  linarith

end
end Adam.Score
