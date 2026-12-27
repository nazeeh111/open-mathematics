import HeatMass
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
Tilted mass and the large-variance endpoint. We use a supporting
line for the power function and the unit volume of each tile. The
upper bound comes from integrating an explicitly rescaled Gaussian.
-/

open Filter MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {t l : ℝ}

def tilt (K : Set (EuclideanSpace ℝ (Fin n))) (l t : ℝ) (y : Fin n → ℝ) : ℝ :=
  heatDensity K t y ^ (1 + l)

def mass (K : Set (EuclideanSpace ℝ (Fin n))) (l t : ℝ) : ℝ :=
  ∫ y, tilt K l t y

def renyi (K : Set (EuclideanSpace ℝ (Fin n))) (l t : ℝ) :=
  -Real.log (mass K l t) / (n * l)

theorem tilt_pos (h : IsIntegerTile K) (l t : ℝ) (y : Fin n → ℝ) :
    0 < tilt K l t y := Real.rpow_pos_of_pos (heatDensity_pos h t y) _

theorem tilt_le (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) (y : Fin n → ℝ) :
    tilt K l t y ≤ heatDensity K t y :=
  Real.rpow_le_self_of_le_one (heatDensity_pos h t y).le (heat_le_one h ht y) (by linarith)

theorem tilt_measurable (h : IsIntegerTile K) (l : ℝ) (ht : 0 < t) :
    AEStronglyMeasurable (tilt K l t) volume := by
  have hm := (heat_integrable h ht).aestronglyMeasurable.aemeasurable
  exact (hm.pow aemeasurable_const).aestronglyMeasurable

theorem tilt_integrable (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) :
    Integrable (tilt K l t) := by
  apply (heat_integrable h ht).mono' (tilt_measurable h l ht)
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_pos (tilt_pos h l t y)]
    exact tilt_le h hl ht y

theorem mass_pos (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) :
    0 < mass K l t := by
  have hs : Function.support (tilt K l t) = univ := by
    ext x
    exact iff_of_true (tilt_pos h l t x).ne' (mem_univ _)
  apply (integral_pos_iff_support_of_nonneg
    (fun y => (tilt_pos h l t y).le) (tilt_integrable h hl ht)).mpr
  rw [hs]
  exact lt_of_lt_of_le (by rw [tile_coordinate_volume h]; exact zero_lt_one)
    (measure_mono (subset_univ (coordinates K)))

private theorem power_tangent {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (hl : 0 < l) :
    p ^ (1 + l) + ((1 + l) * p ^ l) * (z - p) ≤ z ^ (1 + l) := by
  have hratio : 0 < z / p := div_pos hz hp
  have h := one_add_mul_self_le_rpow_one_add
    (by linarith : -1 ≤ z/p - 1) (by linarith : 1 ≤ 1+l)
  rw [show 1 + (z/p-1) = z/p by ring, Real.div_rpow hz.le hp.le] at h
  have bound := (le_div_iff₀ (Real.rpow_pos_of_pos hp (1+l))).mp h
  rw [Real.rpow_add hp, Real.rpow_one] at bound ⊢
  refine le_trans ?_ bound
  exact le_of_eq (by field_simp; ring)

theorem tilt_bound (h : IsIntegerTile K) (hl : 0 < l) (_ht : 0 < t) (y : Fin n → ℝ) :
    tilt K l t y ≤ ∫ x in coordinates K, (kernel t (y - x)) ^ (1 + l) := by
  let p := heatDensity K t y
  let z := fun x => kernel t (y - x)
  let c := (1+l) * p^l
  have hc : Continuous z := (kernel_continuous t).comp (continuous_const.sub continuous_id)
  have hk := coordinates_compact h
  have iz : IntegrableOn z (coordinates K) volume := hc.continuousOn.integrableOn_compact hk
  have ip : IntegrableOn (fun _ => p) (coordinates K) volume :=
    continuous_const.continuousOn.integrableOn_compact hk
  have hlinear : Continuous (fun x => p^(1+l)+ c*(z x-p)) := by fun_prop
  have hp : Continuous (fun x => (z x)^(1+l)) :=
    hc.rpow_const (fun x => Or.inl (kernel_pos _ _).ne')
  calc
    tilt K l t y = ∫ x in coordinates K, p^(1+l) + c * (z x - p) := by
      have i1 : IntegrableOn (fun _ => p^(1+l)) (coordinates K) volume :=
        continuous_const.continuousOn.integrableOn_compact hk
      have i2 : IntegrableOn (fun x => c * (z x - p)) (coordinates K) volume :=
        (iz.sub ip).const_mul c
      rw [integral_add i1 i2, tile_average h, integral_const_mul, integral_sub iz ip,
          tile_average h, show (∫ x in coordinates K, z x) = p from (heat_eq K t y).symm,
          sub_self, mul_zero, add_zero]
      rfl
    _ ≤ _ := integral_mono (hlinear.continuousOn.integrableOn_compact hk)
      (hp.continuousOn.integrableOn_compact hk)
      (fun _ => power_tangent (heatDensity_pos h t y) (kernel_pos _ _) hl)

def gaussianFactor (n : ℕ) (l t : ℝ) :=
  ((amplitude t)^n : ℝ)^(1+l) / (amplitude (t/(1+l)))^n

theorem gaussianFactor_pos (n : ℕ) (l t : ℝ) : 0 < gaussianFactor n l t :=
  div_pos (Real.rpow_pos_of_pos (pow_pos (amplitude_pos t) n) _) (pow_pos (amplitude_pos _) n)

theorem kernel_tilt (hl : 0 < l) (ht : 0 < t) (z : Fin n → ℝ) :
    (kernel t z)^(1+l) = gaussianFactor n l t * kernel (t/(1+l)) z := by
  have e : 0 < 1+l := by linarith
  have hg : (gaussianKernel t z)^(1+l) = gaussianKernel (t/(1+l)) z := by
    unfold gaussianKernel
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have nn : 0 ≤ gaussianKernel t z := (Real.exp_pos _).le
  rw [kernel, Real.mul_rpow (pow_pos (amplitude_pos _) _).le nn,
    hg, gaussianFactor,kernel,← mul_assoc,div_mul_cancel₀ _ (pow_pos (amplitude_pos _) _).ne']

theorem mass_upper (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) :
    mass K l t ≤ gaussianFactor n l t := by
  let b := t/(1+l)
  have hb : 0 < b := by unfold b; positivity
  have hi := (heat_integrable h hb).const_mul (gaussianFactor n l t)
  calc
    mass K l t ≤ ∫ y, gaussianFactor n l t * heatDensity K b y := by
      apply integral_mono (tilt_integrable h hl ht) hi
      intro y
      have he := tilt_bound h hl ht y
      change tilt K l t y ≤ gaussianFactor n l t * heatDensity K b y
      simp_rw [kernel_tilt hl ht] at he
      rw [heat_eq, ← integral_const_mul]
      exact he
    _ = _ := by rw [integral_const_mul,heat_unit h hb,mul_one]

def entropyScale := (2 * Real.pi * Real.exp 1)⁻¹

theorem entropyScale_pos : 0 < entropyScale := by unfold entropyScale; positivity

theorem gaussianFactor_log (n : ℕ) (hl : 0 < l) (ht : 0 < t) :
    Real.log (gaussianFactor n l t) =
      -(n:ℝ)/2 * (l * Real.log (2 * Real.pi * t) + Real.log (1+l)) := by
  have ha := pow_pos (amplitude_pos t) n
  have hb := pow_pos (amplitude_pos (t/(1+l))) n
  rw [gaussianFactor, Real.log_div (Real.rpow_pos_of_pos ha _).ne' hb.ne',
      Real.log_rpow ha, Real.log_pow, Real.log_pow, amplitude, amplitude, Real.log_exp,
      Real.log_exp, ← mul_div_assoc (2 * Real.pi) t (1+l), Real.log_div (by positivity) (by positivity)]
  ring

theorem initial_entropy (h : IsIntegerTile K) (hn : 0 < n) (hl : 0 < l) (ht : 0 < t) :
    Real.log (t/entropyScale)/2 - (l/(1+l))/2 ≤ renyi K l t := by
  have hw : 0 < (n:ℝ)*l := by positivity
  apply (le_div_iff₀ hw).mpr
  have hlog := Real.log_le_log (mass_pos h hl ht) (mass_upper h hl ht)
  rw [gaussianFactor_log n hl ht] at hlog
  have e : t/entropyScale = (2 * Real.pi * t) * Real.exp 1 := by
    rw [entropyScale,div_inv_eq_mul]
    ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hp : 0 < 1+l := by positivity
  have h1 : l * (1 - l/(1+l)) ≤ Real.log (1+l) := by
    rw [show l * (1 - l/(1+l)) = 1 - (1+l)⁻¹ by field_simp]
    exact Real.one_sub_inv_le_log_of_pos hp
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ n by positivity)
  linarith only [hlog,h2]

#print axioms mass_pos
#print axioms mass_upper
#print axioms initial_entropy

end

end IntegerLatticeTiles
