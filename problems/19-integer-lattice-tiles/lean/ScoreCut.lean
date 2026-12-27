import ScoreBounds

/-!
The information controls the size of the score. For a positive
threshold a the function √(2a)/(a+r) suppresses contributions from
small r. Subtracting the corresponding reciprocal at b makes the
primitive bounded on the whole half-line.
-/

open MeasureTheory Real

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {a b t r R : ℝ}

theorem gradient_control (h : IsIntegerTile K) (ht : 0 < t) (y : Fin n → ℝ) :
    t * gradientSquare (information K t) y ≤ 2 * information K t y := by
  have p := posterior_comparison h ht ht (amplitude_pos t) y (posteriorMean K t y)
  rw [moment_around_mean h t y y,add_div] at p
  have hq := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ) by positivity)
    (Real.log_nonpos (intervalMass_pos (β := t) (amplitude_pos t)).le (intervalMass_lt_one ht).le)
  rw [score_norm h,information_eq h,
    show t * (distanceSq y (posteriorMean K t y)/t^2) =
      2 * (distanceSq y (posteriorMean K t y)/(2*t)) by field_simp; ring]
  unfold posteriorVariance at p
  linarith only [p,hq]

def scaledInfo (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Fin n → ℝ) :=
  information K t y / ((n:ℝ)*t)

theorem scaled_nonneg (h : IsIntegerTile K) (ht : 0 < t) (y : Fin n → ℝ) :
    0 ≤ scaledInfo K t y := div_nonneg (information_nonneg h ht y) (by positivity)

theorem gradient_scaled (h : IsIntegerTile K) (ht : 0 < t) (hn : 0 < n)
    (y : Fin n → ℝ) :
    gradientSquare (information K t) y ≤ 2 * n * scaledInfo K t y := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [scaledInfo,show (2:ℝ) * n * (information K t y / ((n:ℝ)*t)) =
      2 * information K t y / t by field_simp; ring]
  rw [le_div_iff₀ ht,mul_comm]
  exact gradient_control h ht y

namespace Cut

def prim (a b r : ℝ) := Real.sqrt (2*a) * (Real.log (a+r) - Real.log (b+r))

def response (a b r : ℝ) := Real.sqrt (2*a) * (1/(a+r) - 1/(b+r))

def slope (a b r : ℝ) := Real.sqrt (2*a) * (-(1/(a+r)^2) + 1/(b+r)^2)

theorem prim_deriv (ha : 0 < a) (hb : a < b) (hr : 0 ≤ r) :
    HasDerivAt (prim a b) (response a b r) r := by
  have bp := ha.trans hb
  exact ((((hasDerivAt_id' r).const_add a).log (by positivity)).sub
    (((hasDerivAt_id' r).const_add b).log (by positivity))).const_mul _

theorem response_deriv (ha : 0 < a) (hb : a < b) (hr : 0 ≤ r) :
    HasDerivAt (response a b) (slope a b r) r := by
  have bp := ha.trans hb
  have d (u : ℝ) (hu : 0 < u) :=
    (hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id' r).const_add u) (by positivity)
  convert ((d a ha).sub (d b bp)).const_mul (Real.sqrt (2*a)) using 1
  unfold slope
  ring

theorem prim_bounds (ha : 0 < a) (hb : a < b) (hr : 0 ≤ r) :
    prim a b 0 ≤ prim a b r ∧ prim a b r ≤ 0 := by
  have bp := ha.trans hb
  constructor
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hb.le hr]
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (sub_nonpos.mpr (Real.log_le_log (by positivity) (by linarith)))

theorem response_bounds (ha : 0 < a) (hb : a < b) (hr : 0 ≤ r) :
    0 ≤ response a b r ∧ response a b r ≤ Real.sqrt (2*a)/a := by
  have bp := ha.trans hb
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith)))
  · unfold response
    rw [← mul_one_div (Real.sqrt (2*a)) a]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (sub_le_self _ (by positivity)).trans
      (one_div_le_one_div_of_le ha (by linarith))

theorem slope_bounds (ha : 0 < a) (hb : a < b) (hr : 0 ≤ r) :
    slope a b r ≤ 0 ∧ r * (-slope a b r) ≤ Real.sqrt (2*a)/a := by
  have bp := ha.trans hb
  have hr1 : 0 < a+r := by positivity
  have hr2 : 0 < b+r := by positivity
  constructor
  · apply mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
    have le := one_div_le_one_div_of_le (pow_pos hr1 2)
      (pow_le_pow_left₀ hr1.le (show a+r ≤ b+r by linarith) 2)
    linarith only [le]
  · unfold slope
    have j : r * (1/(a+r)^2) ≤ 1/a := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) ha]
      nlinarith only [sq_nonneg a,sq_nonneg r,mul_nonneg ha.le hr]
    have k := mul_nonneg hr (show 0 ≤ 1/(b+r)^2 by positivity)
    have q := mul_le_mul_of_nonneg_left
      (show r * (1/(a+r)^2) - r * (1/(b+r)^2) ≤ 1/a by linarith only [j,k])
      (Real.sqrt_nonneg (2*a))
    linear_combination q

theorem unit_bound (ha : 0 < a) (hb : a < b) (hr : 0 ≤ r) :
    2*r*(response a b r)^2 ≤ 1 := by
  have bp := ha.trans hb
  have le : response a b r ≤ Real.sqrt (2*a) * (1/(a+r)) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Real.sqrt_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (response_bounds ha hb hr).1 le 2) (by positivity))
  rw [mul_pow,Real.sq_sqrt (by positivity),div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,
    div_le_one (by positivity)]
  nlinarith only [sq_nonneg (a-r)]

theorem bulk_bound (ha : 0 < a) (hb : a < b) (hl : a ≤ r) (hu : r ≤ R) :
    Real.sqrt (2*a) * (1 - 2*R/b) ≤ 2*r*response a b r := by
  have hp := ha.trans_le hl
  have bp := ha.trans hb
  have h1 : 1 ≤ 2*r/(a+r) := (one_le_div (by positivity)).mpr (by linarith)
  have h2 : 2*r/(b+r) ≤ 2*R/b :=
    div_le_div₀ (by linarith) (by linarith) bp (by linarith)
  rw [response,← mul_assoc, mul_comm (2*r), mul_assoc, mul_sub (2*r),
    ← mul_div_assoc,← mul_div_assoc,mul_one]
  exact mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) (Real.sqrt_nonneg _)

#print axioms unit_bound
#print axioms bulk_bound

end Cut

#print axioms gradient_control

end

end IntegerLatticeTiles
