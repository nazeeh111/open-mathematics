import Prophet58.Cells
import Prophet58.Labels
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Linear functionals used in the separating argument. The second index is
one less than the rejection budget. The supply has total mass k+m+2.
-/

namespace Prophet58.Threshold
noncomputable section
open Set MeasureTheory Filter Topology

def supply (k m : ℕ) (f : ℝ → ℝ) :=
  ((k:ℝ)+m+2) * (Beta.norm k m *
    (∫ x in (0:ℝ)..1, Beta.dens k m x * f x))

variable {f g : ℝ → ℝ} {k m : ℕ}

theorem supplied (k m : ℕ) (f : ℝ → ℝ) : supply k (m+1) f = aggregate k m f := by
  rw [supply,aggregate,Nat.cast_succ,show (k:ℝ)+(m+1)+2=k+m+3 by ring]

theorem unit_mass (k m : ℕ) : supply k m (fun _ => 1) = (k:ℝ)+m+2 := by
  have e := Beta.normalized k m
  unfold Beta.mass at e
  simp only [supply,mul_one,e]

theorem capped_mass (k m : ℕ) {q : ℝ} (hq : q ∈ unit) :
    supply k m (fun x => min x q) = Beta.capped q (k+m+2) (k+1) := by
  rw [Beta.benchmark k m hq.1 hq.2,supply,← mul_assoc]
  rfl

theorem dens_cont (k m : ℕ) : Continuous (Beta.dens k m) := by
  unfold Beta.dens
  fun_prop

theorem norm_pos (k m : ℕ) : 0 < Beta.norm k m := by
  have h (i : ℕ) : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  exact div_pos (h _) (mul_pos (h _) (h _))

theorem weight_pos (k m : ℕ) {q : ℝ} (hq : q ∈ unit) :
    0 ≤ Beta.dens k m q := mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _)

theorem supply_mono (k m : ℕ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q ∈ unit, f q ≤ g q) : supply k m f ≤ supply k m g := by
  unfold supply
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (norm_pos _ _).le
  exact intervalIntegral.integral_mono_on zero_le_one
    (((dens_cont k m).mul hf).intervalIntegrable _ _)
    (((dens_cont k m).mul hg).intervalIntegrable _ _)
    (fun q hq => mul_le_mul_of_nonneg_left (h q hq) (weight_pos k m hq))

theorem supply_add (k m : ℕ) (hf : Continuous f) (hg : Continuous g) :
    supply k m (f+g) = supply k m f + supply k m g := by
  simp only [supply,Pi.add_apply,mul_add]
  rw [intervalIntegral.integral_add (((dens_cont k m).mul hf).intervalIntegrable _ _)
      (((dens_cont k m).mul hg).intervalIntegrable _ _)]
  ring

theorem supply_mul (k m : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    supply k m (c • f) = c * supply k m f := by
  simp only [supply,Pi.smul_apply,smul_eq_mul,mul_left_comm (Beta.dens k m _) c]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem supply_const (k m : ℕ) (c : ℝ) :
    supply k m (fun _ => c) = c * ((k:ℝ)+m+2) := by
  simpa only [Pi.smul_def,smul_eq_mul,mul_one,unit_mass] using
    supply_mul k m c (fun _ => 1)

theorem supply_pos_at (h : 0 < supply k m f) (hf : Continuous f) :
    ∃ a ∈ unit, 0 < f a := by
  by_contra! hx
  have t := supply_mono k m hf continuous_const (g := fun _ => 0) hx
  rw [supply_const,zero_mul] at t
  exact (not_le.mpr h) t

theorem supply_cont (k m : ℕ) :
    Continuous (fun D => supply k m (roof k (m+1) D)) := by
  have hc : Continuous (Function.uncurry
      (fun D q => Beta.dens k m q * roof k (m+1) D q)) :=
    ((dens_cont k m).comp continuous_snd).mul (roof_cont k (m+1))
  exact continuous_const.mul (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hc 0 1))

theorem supply_limit (k m : ℕ) {F : ℕ → ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Continuous (F n)) (hb : ∀ n q, q ∈ unit → |F n q| ≤ B)
    (ht : ∀ q ∈ Ioo (0:ℝ) 1, Tendsto (fun n => F n q) atTop (𝓝 (f q))) :
    Tendsto (fun n => supply k m (F n)) atTop (𝓝 (supply k m f)) := by
  have h (φ : ℝ → ℝ) :
      supply k m φ = ((k:ℝ)+m+2) * (Beta.norm k m *
          (∫ x in Ioo (0:ℝ) 1, Beta.dens k m x * φ x)) := by
    rw [supply,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  simp only [h]
  apply Tendsto.const_mul
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence
    (fun x => ‖Beta.dens k m x‖ * B)
  · exact fun n => ((dens_cont k m).mul (hf n)).aestronglyMeasurable
  · exact ((dens_cont k m).norm.mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul,Real.norm_eq_abs (F n x)]
    exact mul_le_mul_of_nonneg_left (hb n x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (ht x hx).const_mul _

end
end Prophet58.Threshold
