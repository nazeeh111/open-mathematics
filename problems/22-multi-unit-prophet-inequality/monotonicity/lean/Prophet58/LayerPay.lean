import Prophet58.Locus
import Mathlib.MeasureTheory.Integral.Prod

/-!
The sharp lower certificate works on all probability laws of finite
positive mean. We define the integrated upper quantile directly by
integrating the minimum of the cutoff and the tail probability.
-/

namespace Prophet58.Threshold
noncomputable section
open Set MeasureTheory Filter Function

def portion (L : Law) (q t : ℝ) := min (max q 0) (freq L t)
def integrated (L : Law) (q : ℝ) := ∫ t, portion L q t ∂heights

variable (L : Law)

theorem freq_meas : Measurable (freq L) := by
  have h : Antitone (freq L) := by
    intro x y h
    exact measureReal_mono (μ := L.μ) (fun z hz => lt_of_le_of_lt h hz)
  exact h.measurable

theorem small_part (q t : ℝ) : ‖portion L q t‖ ≤ freq L t := by
  rw [Real.norm_of_nonneg (show 0 ≤ portion L q t from
    le_min (le_max_right _ _) (freq_range L t).1)]
  exact min_le_right _ _

theorem measurable_part (q : ℝ) : Measurable (portion L q) :=
  measurable_const.min (freq_meas L)

theorem part_int (q : ℝ) : Integrable (portion L q) heights :=
  (freq_int L).mono' (measurable_part L q).aestronglyMeasurable
    (Eventually.of_forall (small_part L q))

theorem continuous_reward : Continuous (integrated L) := by
  exact continuous_of_dominated (F := portion L)
    (fun q => (measurable_part L q).aestronglyMeasurable)
    (fun q => Eventually.of_forall (small_part L q))
    (freq_int L) (Eventually.of_forall fun t =>
      (continuous_id.max continuous_const).min continuous_const)

theorem part_range (q : ℝ) : integrated L q ∈ Icc 0 (mean L) := by
  unfold integrated
  constructor
  · exact integral_nonneg (fun t => le_min (le_max_right _ _) (freq_range L t).1)
  rw [← freq_mean]
  exact integral_mono (part_int L q) (freq_int L) (fun t => min_le_right _ _)

theorem part_top : integrated L 1 = mean L := by
  rw [← freq_mean]
  exact integral_congr_ae (Eventually.of_forall fun t =>
    min_eq_right ((freq_range L t).2.trans (le_max_left _ _)))

theorem interchange (k m : ℕ) :
    supply k m (integrated L) = prophet L (k+m+2) (k+1) := by
  let G := fun x t => Beta.dens k m x * portion L x t
  have h1 : Integrable (fun x => ‖Beta.dens k m x‖) (volume.restrict (Ioc 0 1)) :=
    (dens_cont k m).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h : Integrable (uncurry G) ((volume.restrict (Ioc 0 1)).prod heights) := by
    apply (h1.mul_prod (freq_int L)).mono'
    · have hf : Measurable (uncurry G) :=
        ((dens_cont k m).measurable.comp measurable_fst).mul
          ((measurable_fst.max measurable_const).min ((freq_meas L).comp measurable_snd))
      exact hf.aestronglyMeasurable
    · refine Eventually.of_forall ?_
      intro z
      dsimp only [Function.uncurry,G]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (small_part _ _ _) (norm_nonneg _)
  have he (x : ℝ) :
      Beta.dens k m x * integrated L x = ∫ t, G x t ∂heights :=
    (integral_const_mul _ _).symm
  simp only [supply,intervalIntegral.integral_of_le zero_le_one,he]
  rw [integral_integral_swap h,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun t => ?_)
  change _ = Beta.capped (freq L t) (k+m+2) (k+1)
  rw [← capped_mass k m (show freq L t ∈ unit from freq_range L t),
      supply,intervalIntegral.integral_of_le zero_le_one]
  refine congrArg (fun v => ((k:ℝ)+m+2)*(Beta.norm k m * v)) ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp [G,portion,max_eq_left hx.1.le]

theorem rows (n k : ℕ) : Bounds n k (integrated L) (online L) := by
  refine ⟨(fun n => by cases n <;> rfl),(fun _ => rfl),?_⟩
  intro i _ j _ q hq
  have e := row_value L i j hq.1 (sub_nonneg.mpr hq.2)
  simp only [layer,add_sub_cancel,one_mul,mul_one] at e
  rw [line,le_sub_iff_add_le,integrated,mix,← add_assoc]
  simp only [portion,max_eq_left hq.1]
  simpa only [show q + (1 - q) = 1 by ring,mul_one,one_mul] using e

theorem lower_all (k m : ℕ) (A : Maximizer k m) :
    prophet L (k+m+2) (k+1) ≤ supply k m A.f * online L (k+m+2) (k+1) := by
  have h := A.certificate (integrated L) _ (continuous_reward L)
    (supports (continuous_reward L) k (m+1))
  rw [interchange,matrix,show k+1+(m+1)=k+m+2 by omega] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (minimal (continuous_reward L) (rows L _ _) le_rfl le_rfl) A.fee_pos.le)

theorem lower_inf (k m : ℕ) (A : Maximizer k m) :
    (supply k m A.f)⁻¹ ≤ val (k+1) (k+m+2) := by
  apply val_lower
  intro D
  have g := D.positive.trans_le (prophet_min D (k+m+1) k)
  rw [le_div_iff₀ g,inv_mul_le_iff₀ A.fee_pos]
  exact lower_all D k m A

end
end Prophet58.Threshold
