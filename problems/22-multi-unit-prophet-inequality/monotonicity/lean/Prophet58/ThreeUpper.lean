import Prophet58.FourPoint
import Prophet58.Fixed
import Prophet58.Assembly

/-!
Upper certificates by Bellman recursion for a single ordinary law.
The resulting strict comparison uses the *universal* lower bound
of ThreeLower on the shorter side.
-/

namespace Prophet58.Three
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal

theorem areas (x y z' : ℝ) :
    (∫ t, (Ioo (0:ℝ) middle).indicator (fun _ => x) t +
        (Ico middle 1).indicator (fun _ => y) t +
        (Ico 1 peak).indicator (fun _ => z') t ∂heights) =
    middle*x + (1-middle)*y + (peak-1)*z' := by
  obtain ⟨h₁,h₂,h₃⟩ := support_order
  have e : heights.restrict (Ioo 0 middle) = volume.restrict (Ioo 0 middle) := by
    rw [heights,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0:ℝ) middle ⊆ Ioi 0 from fun _ h => h.1)]
  have f : heights.restrict (Ico middle 1) = volume.restrict (Ico middle 1) := by
    rw [heights,Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (show Ico middle 1 ⊆ Ioi 0 from fun _ h => h₁.trans_le h.1)]
  have g : heights.restrict (Ico 1 peak) = volume.restrict (Ico 1 peak) := by
    rw [heights,Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (show Ico 1 peak ⊆ Ioi 0 from fun _ h => zero_lt_one.trans_le h.1)]
  have i : IntegrableOn (fun _ => x) (Ioo 0 middle) heights := by
    rw [IntegrableOn,e]
    exact integrableOn_const.mpr (Or.inr (by rw [volume_Ioo]; exact ENNReal.ofReal_lt_top))
  have j : IntegrableOn (fun _ => y) (Ico middle 1) heights := by
    rw [IntegrableOn,f]
    exact integrableOn_const.mpr (Or.inr (by rw [volume_Ico]; exact ENNReal.ofReal_lt_top))
  have k : IntegrableOn (fun _ => z') (Ico 1 peak) heights := by
    rw [IntegrableOn,g]
    exact integrableOn_const.mpr (Or.inr (by rw [volume_Ico]; exact ENNReal.ofReal_lt_top))
  have a₁ := i.integrable_indicator measurableSet_Ioo
  have a₂ := j.integrable_indicator measurableSet_Ico
  have a₃ := k.integrable_indicator measurableSet_Ico
  have a₁₂ : Integrable (fun t => (Ioo (0:ℝ) middle).indicator (fun _ => x) t +
       (Ico middle 1).indicator (fun _ => y) t) heights := a₁.add a₂
  rw [integral_add a₁₂ a₃,integral_add a₁ a₂,
      integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ico,
      integral_indicator measurableSet_Ico,e,f,g,
      setIntegral_const,setIntegral_const,setIntegral_const,
      volume_real_Ioo,volume_real_Ico,volume_real_Ico]
  simp [sub_zero,max_eq_left h₁.le,max_eq_left (sub_nonneg.mpr h₂.le),
    max_eq_left (sub_nonneg.mpr h₃.le),smul_eq_mul]

theorem layers (n k : ℕ) : prophet witness n k =
    middle*Beta.capped p n k + (1-middle)*Beta.capped z n k +
      (peak-1)*Beta.capped tiny n k := by
  unfold prophet
  rw [← areas]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  change 0 < t at ht
  rw [witness_freq ht]
  obtain ⟨_,hm,hp⟩ := support_order
  by_cases h : t < middle
  · simp [indicator,h,ht,not_le.mpr h,not_le.mpr (h.trans hm)]
  by_cases u : t < 1
  · simp [indicator,h,u,le_of_not_gt h,not_le.mpr u]
  by_cases y : t < peak <;> simp [indicator,h,u,y,le_of_not_gt u,Ternary.zero_capped]

def upper : ℝ := 93365316980676836627063623 / 10^26

set_option maxHeartbeats 2500000 in
theorem direct :
    online witness 3 2 < upper * prophet witness 3 2 ∧
    online witness 4 2 < 921/1000 * prophet witness 4 2 := by
  rw [layers,layers]
  simp only [show (4:ℕ) = .succ 3 by rfl,show (3:ℕ) = .succ 2 by rfl,
      show (2:ℕ) = .succ 1 by rfl,show (1:ℕ) = .succ 0 by rfl,
      bellman,Ternary.no_slot,Ternary.no_time,Beta.capped]
  norm_num [upper,middle,peak,p,z,tiny,max_def]

theorem enclosure :
    93365316980676836627063622/10^26 < val 2 3 ∧
    val 2 3 < 93365316980676836627063623/10^26 := by
  refine ⟨universal_lower,lt_of_le_of_lt (val_upper witness 2 1) ?_⟩
  exact (div_lt_iff₀ (witness.positive.trans_le (prophet_min witness 2 1))).mpr direct.1

theorem four_bound : val 2 4 < 921/1000 := by
  refine lt_of_le_of_lt (val_upper witness 3 1) ?_
  exact (div_lt_iff₀ (witness.positive.trans_le (prophet_min witness 3 1))).mpr direct.2

theorem second_step : requested 2 3 ≤ val 2 3 - val 2 4 := by
  have s : √((2:ℝ)/((3+1)*(3+1-2))) ≤ 1 := by rw [sqrt_le_one]; norm_num
  unfold requested
  push_cast
  linarith only [s,universal_lower,four_bound]

end
end Prophet58.Three
