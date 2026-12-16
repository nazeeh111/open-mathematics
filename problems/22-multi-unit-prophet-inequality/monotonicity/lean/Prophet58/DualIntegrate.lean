import Prophet58.DualOriginal
import Prophet58.DualLayers

/-! Interchange the layer integral and the beta multiplier, including
unbounded rewards and atoms, with the first moment as majorant. -/
namespace Prophet58.Dual
noncomputable section
open Set MeasureTheory Filter Function

variable (L : Law) (m : ℕ) {p : ℝ}

theorem small_min {s q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ‖min p (q*s)‖ ≤ ‖s‖*q := by
  rw [show ‖s‖*q = ‖q*s‖ by rw [norm_mul,Real.norm_of_nonneg hq,mul_comm]]
  rcases le_total p (q*s) with a|a
  · rw [min_eq_left a,Real.norm_of_nonneg hp,Real.norm_of_nonneg (hp.trans a)]
    exact a
  · rw [min_eq_right a]

def atHeight (p x t : ℝ) := Beta.densityTerm m (freq L t) p x

theorem integrable_height (hp : 0 ≤ p) :
    Integrable (uncurry (atHeight L m p))
      ((volume.restrict (Ioc 0 1)).prod heights) := by
  let weight := fun x : ℝ => ‖x^m‖ * ‖p+(1-p)*x‖
  have hc : Continuous weight := by unfold weight; fun_prop
  have hi : Integrable weight (volume.restrict (Ioc 0 1)) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply (hi.mul_prod (freq_int L)).mono'
  · have hf := (Threshold.freq_meas L).comp
      (measurable_snd : Measurable (fun z : ℝ × ℝ => z.2))
    have e : Measurable (uncurry (atHeight L m p)) :=
      (measurable_fst.pow_const m).mul (measurable_const.min
        (hf.mul (measurable_const.add (measurable_const.mul measurable_fst))))
    exact e.aestronglyMeasurable
  · refine Eventually.of_forall ?_
    intro z
    dsimp only [uncurry,atHeight,Beta.densityTerm,weight]
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (small_min hp (freq_range L z.2).1) (norm_nonneg _)

theorem integral_height (hp : 0 < p) (hu : p ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t, atHeight L m p x t ∂heights) =
      mean L * (density m (oddsValue L) p x + x^m*p) := by
  let z := (1-p)*x/p
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (sub_nonneg.mpr hu) hx) hp.le
  have eq : p*(1+z) = p+(1-p)*x := by
    unfold z
    rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  calc
    _ = x^m * (p * (∫ t, min 1 (freq L t*(1+z)) ∂heights)) := by
      rw [← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro t
      dsimp only [atHeight,Beta.densityTerm]
      rw [mul_min_of_nonneg _ _ hp.le,mul_one,mul_left_comm p (freq L t),eq]
    _ = _ := by
      rw [← odds_line L hz]
      unfold density z
      ring

theorem total_slice (hp : 0 < p) (hu : p ≤ 1) :
    Integrable (fun t => Beta.slice m (freq L t) 0 1 p) heights ∧
    (∫ t, Beta.slice m (freq L t) 0 1 p ∂heights) =
      mean L * (amount m (oddsValue L) p + ((m:ℝ)+2)*p) := by
  have i := integrable_height L m hp.le
  let R := volume.restrict (Ioc (0:ℝ) 1)
  have swap : (∫ t, ∫ x, atHeight L m p x t ∂R ∂heights) =
      ∫ x, ∫ t, atHeight L m p x t ∂heights ∂R :=
    (integral_integral_swap i).symm
  have w : (∫ x, ∫ t, atHeight L m p x t ∂heights ∂R) =
      ∫ x in (0:ℝ)..1, mean L * (density m (oddsValue L) p x+x^m*p) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc (fun _ hx =>
      integral_height L m hp hu hx.1.le)
  have hc : Continuous (density m (oddsValue L) p) := by
    have hr := (table_supports L).continuous
    unfold density
    fun_prop
  have hd : Continuous (fun x : ℝ => x^m*p) := by fun_prop
  constructor
  · simp only [Beta.slice,intervalIntegral.integral_of_le zero_le_one]
    exact i.integral_prod_right.const_mul _
  have pow := Beta.power_segment m 0 1
  simp only [one_pow,zero_pow (show m+1≠0 by omega),sub_zero] at pow
  simp only [Beta.slice,intervalIntegral.integral_of_le zero_le_one]
  rw [integral_const_mul]
  change ((m:ℝ)+1)*((m:ℝ)+2) * (∫ t, ∫ x, atHeight L m p x t ∂R ∂heights) = _
  rw [swap,w,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const]
  unfold amount
  linear_combination (mean L*((m:ℝ)+2)*p)*pow

theorem due_integral (hp : 0 < p) (hu : p ≤ 1) :
    Integrable (fun t => due m (freq L t) p) heights ∧
    (∫ t, due m (freq L t) p ∂heights) = mean L * amount m (oddsValue L) p := by
  obtain ⟨i,e⟩ := total_slice L m hp hu
  have j := (freq_int L).const_mul (((m:ℝ)+2)*p)
  refine ⟨i.sub j,?_⟩
  unfold due
  rw [integral_sub i j,e,integral_const_mul,freq_mean]
  ring

end
end Prophet58.Dual
