import Pointwise
import HeatProfile
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
The one-dimensional defect is strictly positive for every positive
variance. Only Gaussian normalization and nonzero mass off the interval
are needed. Positivity of the integral uses no numerical estimates.
-/

open Filter MeasureTheory Set

namespace IntegerLatticeTiles

noncomputable section

def densityOne (b x : ℝ) := amplitude b * Real.exp (-(x^2)/(2*b))

theorem gaussian_integrable {b : ℝ} (hb : 0 < b) : Integrable (densityOne b) := by
  have hi := (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*b))).const_mul (amplitude b)
  convert hi using 1
  funext x
  unfold densityOne
  congr 2
  ring

theorem amplitude_normalized {b : ℝ} (hb : 0 < b) :
    amplitude b * Real.sqrt (2 * Real.pi * b) = 1 := by
  have hp : 0 < 2 * Real.pi * b := by positivity
  have hsq : (amplitude b * Real.sqrt (2 * Real.pi * b))^2 = 1 := by
    rw [mul_pow, Real.sq_sqrt hp.le, amplitude, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-(Real.log (2 * Real.pi * b)) / 2) =
        -(Real.log (2 * Real.pi * b)) by norm_num; ring,
      Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
  have hpos := mul_pos (amplitude_pos b) (Real.sqrt_pos.mpr hp)
  nlinarith

theorem gaussian_unit {b : ℝ} (hb : 0 < b) :
    (∫ x, densityOne b x) = 1 := by
  have e : densityOne b =
      fun x => amplitude b * Real.exp (-(1/(2*b)) * x^2) := by
    funext x
    unfold densityOne
    congr 2
    ring
  rw [e, integral_const_mul, integral_gaussian,
    show Real.pi / (1/(2*b)) = 2*Real.pi*b by rw [div_div_eq_mul_div]; ring]
  exact amplitude_normalized hb

theorem intervalMass_lt_one {b : ℝ} (hb : 0 < b) :
    intervalMass b (amplitude b) < 1 := by
  let s := Ico (-(1/2 : ℝ)) (1/2)
  have hi := gaussian_integrable hb
  have hp (x : ℝ) : 0 < densityOne b x := mul_pos (amplitude_pos _) (Real.exp_pos _)
  have hset : Function.support (densityOne b) = univ := by
    ext x
    exact iff_of_true (hp x).ne' (mem_univ x)
  have off : 0 < ∫ x in sᶜ, densityOne b x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x => (hp x).le) hi.integrableOn).mpr
    rw [hset,univ_inter]
    have hs : Ico (1 : ℝ) 2 ⊆ sᶜ := by
      intro x hx h
      linarith [hx.1,h.2]
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Real.volume_Ico]
    norm_num
  have hs : MeasurableSet s := measurableSet_Ico
  have h := integral_add_compl hs hi
  rw [gaussian_unit hb] at h
  change (∫ x in s, densityOne b x) < 1
  linarith only [h,off]

theorem loss_pos {v r : ℝ} (hv : 0 < v) (hr : 0 ≤ r) : 0 < loss v r :=
  neg_pos.mpr (Real.log_neg (intervalMass_pos (amplitude_pos _))
    (intervalMass_lt_one (by positivity)))

theorem loss_continuous {v : ℝ} (hv : 0 < v) : ContinuousOn (loss v) (Ici 0) := by
  rw [continuousOn_iff_continuous_restrict]
  let b := fun r : Ici (0 : ℝ) => v / (1 + r.val)
  have bp (r : Ici (0 : ℝ)) : 0 < b r := div_pos hv (by linarith [show 0 ≤ r.val from r.property])
  have bc : Continuous b :=
    continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun r => by linarith [show 0 ≤ r.val from r.property])
  have ac : Continuous (fun r => amplitude (b r)) := by
    unfold amplitude
    have hn (r) : 2 * Real.pi * b r ≠ 0 := (mul_pos (by positivity) (bp r)).ne'
    exact Real.continuous_exp.comp
      ((((continuous_const.mul bc).log hn).neg).div_const 2)
  have h : Continuous (fun r => intervalMass (b r) (amplitude (b r))) := by
    have hd : Continuous (fun p : Ici (0 : ℝ) × ℝ => densityOne (b p.1) p.2) := by
      have hn (p : Ici (0 : ℝ) × ℝ) : 2 * b p.1 ≠ 0 := (mul_pos (by norm_num) (bp p.1)).ne'
      exact (ac.comp continuous_fst).mul (Real.continuous_exp.comp
        ((continuous_snd.pow 2).neg.div (continuous_const.mul (bc.comp continuous_fst)) hn))
    unfold intervalMass
    simp_rw [← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r x => densityOne (b r) x) hd _ _
  exact (h.log (fun _ => (intervalMass_pos (amplitude_pos _)).ne')).neg

theorem gain_pos {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    0 < gain (loss v) t := by
  apply intervalIntegral.integral_pos ht
  · exact (loss_continuous hv).mono Icc_subset_Ici_self
  · exact fun x hx => (loss_pos hv hx.1.le).le
  · exact ⟨0, ⟨le_rfl,ht.le⟩,loss_pos hv le_rfl⟩

#print axioms loss_pos
#print axioms gain_pos

end

end IntegerLatticeTiles
