import TileDomain

/-! A relative-entropy estimate for the actual Gaussian posterior on an
integer tile. All integrals are over the indicated sets with Lebesgue
measure. The comparison Gaussian can be centered at an arbitrary point,
including the posterior mean. -/

open MeasureTheory Filter Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- The one-coordinate mass. The amplitude is explicit so the estimate
is independent of any convention about normalizing a Gaussian kernel. -/
def intervalMass (β a : ℝ) :=
  ∫ z in Ico (-(1 / 2) : ℝ) (1 / 2), a * Real.exp (-(z ^ 2) / (2 * β))

theorem intervalMass_pos {β a : ℝ} (ha : 0 < a) : 0 < intervalMass β a := by
  let f := fun z : ℝ => a * Real.exp (-(z ^ 2) / (2 * β))
  have hp (x : ℝ) : 0 < f x := mul_pos ha (Real.exp_pos _)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Ico (-(1 / 2)) (1 / 2)) volume :=
    integrableOn_Icc_iff_integrableOn_Ico.mp (hc.continuousOn.integrableOn_compact isCompact_Icc)
  have hs : Function.support f = univ := by
    ext x
    exact iff_of_true (hp x).ne' (mem_univ _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun x => (hp x).le)) hi).mpr
  rw [hs, univ_inter, Real.volume_Ico]
  norm_num

def distanceSq (m x : Fin n → ℝ) := ∑ i, (x i - m i) ^ 2

theorem distanceSq_continuous (m : Fin n → ℝ) : Continuous (distanceSq m) := by
  unfold distanceSq
  fun_prop

def weight (t : ℝ) (y x : Fin n → ℝ) := gaussianKernel t (x - y)

theorem weight_eq (t : ℝ) (y x : Fin n → ℝ) :
    weight t y x = Real.exp (-(distanceSq y x) / (2 * t)) := rfl

theorem weight_pos (t : ℝ) (y x : Fin n → ℝ) : 0 < weight t y x := Real.exp_pos _

theorem weight_continuous (t : ℝ) (y : Fin n → ℝ) : Continuous (weight t y) := by
  change Continuous (fun x => Real.exp (-(distanceSq y x) / (2 * t)))
  exact Real.continuous_exp.comp ((distanceSq_continuous y).neg.div_const (2*t))

def normalizer (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Fin n → ℝ) :=
  ∫ x in coordinates K, weight t y x

def posteriorDensity (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y x : Fin n → ℝ) := weight t y x / normalizer K t y

theorem normalizer_pos (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) :
    0 < normalizer K t y := by
  have hi : IntegrableOn (weight t y) (coordinates K) volume :=
    (weight_continuous t y).continuousOn.integrableOn_compact (coordinates_compact h)
  have hs : Function.support (weight t y) = univ := by
    ext x
    exact iff_of_true (weight_pos t y x).ne' (mem_univ _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun x => (weight_pos t y x).le)) hi).mpr
  rw [hs, univ_inter, tile_coordinate_volume h]
  exact zero_lt_one

theorem posterior_unit (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) :
    (∫ x in coordinates K, posteriorDensity K t y x) = 1 := by
  unfold posteriorDensity
  rw [integral_div]
  exact div_self (normalizer_pos h t y).ne'

private theorem gibbs_scalar {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * (Real.log v - Real.log u) ≤ v - u := by
  rw [← Real.log_div hv.ne' hu.ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hu)) hu.le).trans
  have e : u * (v / u) = v := by field_simp
  rw [mul_sub, e, mul_one]

/-- The density bound used as the reference in Gibbs' inequality. -/
def referenceDensity (β a : ℝ) (m x : Fin n → ℝ) :=
  a ^ n * weight β m x / intervalMass β a ^ n

theorem reference_mass_le_one (h : IsIntegerTile K) {β a : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (m : Fin n → ℝ) :
    (∫ x in coordinates K, referenceDensity β a m x) ≤ 1 := by
  unfold referenceDensity
  rw [integral_div]
  exact (div_le_one (pow_pos (intervalMass_pos ha) _)).mpr (tile_gaussian_mass h hβ ha.le m)

theorem reference_log {β a : ℝ} (ha : 0 < a) (m x : Fin n → ℝ) :
    Real.log (referenceDensity β a m x) = n * Real.log a -
      distanceSq m x / (2 * β) - n * Real.log (intervalMass β a) := by
  have hq : 0 < intervalMass β a := intervalMass_pos ha
  unfold referenceDensity
  rw [Real.log_div (mul_pos (pow_pos ha _) (weight_pos _ _ _)).ne' (pow_pos hq _).ne',
    Real.log_mul (pow_pos ha _).ne' (weight_pos _ _ _).ne', Real.log_pow, Real.log_pow,
    weight_eq, Real.log_exp, neg_div, sub_eq_add_neg (↑n * Real.log a)]

theorem posterior_log (h : IsIntegerTile K) (t : ℝ) (y x : Fin n → ℝ) :
    Real.log (posteriorDensity K t y x) =
      -(distanceSq y x) / (2 * t) - Real.log (normalizer K t y) := by
  rw [posteriorDensity, Real.log_div (weight_pos _ _ _).ne' (normalizer_pos h t y).ne',
    weight_eq, Real.log_exp]

/-- Conditional second moment about a specified estimator. -/
def moment (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y m : Fin n → ℝ) :=
  ∫ x in coordinates K, posteriorDensity K t y x * distanceSq m x

/-- The left side is the posterior entropy at the observation y. The
integral bound on the reference density supplies the logarithmic loss
multiplied by the dimension. -/
theorem posterior_comparison (h : IsIntegerTile K) {t β a : ℝ}
    (_ht : 0 < t) (hβ : 0 < β) (ha : 0 < a) (y m : Fin n → ℝ) :
    Real.log (normalizer K t y) + moment K t y y / (2 * t) ≤
      -(n * Real.log a) + moment K t y m / (2 * β) + n * Real.log (intervalMass β a) := by
  let p := posteriorDensity K t y
  let r := referenceDensity β a m
  let d := n * Real.log a + Real.log (normalizer K t y) - n * Real.log (intervalMass β a)
  have hp : Continuous p := (weight_continuous t y).div_const _
  have hr : Continuous r := (continuous_const.mul (weight_continuous β m)).div_const _
  have pp (x) : 0 < p x := div_pos (weight_pos t y x) (normalizer_pos h t y)
  have pr (x) : 0 < r x := div_pos (mul_pos (pow_pos ha _) (weight_pos β m x))
    (pow_pos (intervalMass_pos ha) _)
  have hc := coordinates_compact h
  have ip : IntegrableOn p (coordinates K) volume := hp.continuousOn.integrableOn_compact hc
  have ir : IntegrableOn r (coordinates K) volume := hr.continuousOn.integrableOn_compact hc
  have im (z : Fin n → ℝ) (c : ℝ) :
      IntegrableOn (fun x => p x * distanceSq z x / c) (coordinates K) volume :=
    ((hp.mul (distanceSq_continuous z)).div_const c).continuousOn.integrableOn_compact hc
  have ic : IntegrableOn (fun x => d * p x) (coordinates K) volume :=
    (continuous_const.mul hp).continuousOn.integrableOn_compact hc
  have le :
      (∫ x in coordinates K, d * p x + p x * distanceSq y x / (2 * t) -
        p x * distanceSq m x / (2 * β)) ≤ ∫ x in coordinates K, (r x - p x) := by
    refine setIntegral_mono_on ((ic.add (im y _)).sub (im m _)) (ir.sub ip)
      hc.measurableSet ?_
    intro x _
    refine le_trans (le_of_eq ?_) (gibbs_scalar (pp x) (pr x))
    have lv : Real.log (r x) = _ := reference_log (β := β) ha m x
    have lu : Real.log (p x) = _ := posterior_log h t y x
    rw [lv, lu]
    dsimp [d]
    ring
  have p1 : (∫ x in coordinates K, p x) = 1 := posterior_unit h t y
  have r1 : (∫ x in coordinates K, r x) ≤ 1 := reference_mass_le_one h hβ ha m
  have il : IntegrableOn (fun x => d * p x + p x * distanceSq y x / (2 * t))
      (coordinates K) volume := ic.add (im y (2 * t))
  rw [integral_sub il (im m (2 * β)), integral_add ic (im y (2 * t)),
      integral_const_mul, integral_div, integral_div, integral_sub ir ip, p1, mul_one] at le
  change d + moment K t y y / (2 * t) - moment K t y m / (2 * β) ≤
    (∫ x in coordinates K, r x) - 1 at le
  unfold d at le
  linarith only [le, r1]

#print axioms posterior_unit
#print axioms reference_mass_le_one
#print axioms posterior_comparison

end

end IntegerLatticeTiles
