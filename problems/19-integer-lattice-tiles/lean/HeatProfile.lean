import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The scalar part of the tilted entropy argument. A single integrating
factor incorporates both the accumulated loss and the cost of tilting.
The endpoint used here is at infinite variance.
-/

open Filter Set
open scoped Topology

namespace IntegerLatticeTiles

noncomputable section

def referenceEntropy (v t : ℝ) := Real.log (1 + t / v) / 2

def gain (L : ℝ → ℝ) (b : ℝ) := ∫ r in (0 : ℝ)..b, L r

def profile (L : ℝ → ℝ) (v t : ℝ) :=
  referenceEntropy v t + t / (t + v) * gain L (v / t)

def adjustedEntropy (H L : ℝ → ℝ) (v d t : ℝ) :=
  (1 + v / t) * (H t - referenceEntropy v t + d / 2) - gain L (v / t)

variable {H L : ℝ → ℝ} {v d t p : ℝ}

theorem gain_deriv (h : ContinuousOn L (Ici 0)) (ht : 0 < t) :
    HasDerivAt (gain L) (L t) t := by
  have hi : ContinuousOn L (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    exact h.mono Icc_subset_Ici_self
  have hc : ContinuousAt L t := h.continuousAt (Ici_mem_nhds ht)
  exact intervalIntegral.integral_hasDerivAt_right
    hi.intervalIntegrable ((h.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter
      isOpen_Ioi t ht) hc

theorem reference_deriv (hv : 0 < v) (ht : 0 < t) :
    HasDerivAt (referenceEntropy v) (1 / (2 * (v + t))) t := by
  have hp : 0 < 1 + t / v := by positivity
  have hh := (((hasDerivAt_id' t).div_const v).const_add 1).log hp.ne'
  convert hh.div_const 2 using 1
  field_simp
  ring

theorem adjusted_deriv (hL : ContinuousOn L (Ici 0)) (hv : 0 < v)
    (ht : 0 < t) (hp : HasDerivAt H p t) :
    HasDerivAt (adjustedEntropy H L v d)
      (v / t^2 * (t * (1 + t / v) * p - t / (2*v) -
        (H t - referenceEntropy v t + d / 2) + L (v / t))) t := by
  have hr : HasDerivAt (fun u => v / u) (-v / t^2) t := by
    convert (hasDerivAt_const t v).div (hasDerivAt_id' t) ht.ne' using 1
    ring
  have hg := (gain_deriv hL (div_pos hv ht)).comp t hr
  have hb := (hp.sub (reference_deriv hv ht)).add_const (d/2)
  have hh := ((hr.const_add 1).mul hb).sub hg
  convert hh using 1
  field_simp
  ring

theorem adjusted_antitone (hL : ContinuousOn L (Ici 0)) (hv : 0 < v) (hd : 0 ≤ d)
    (flow : ∀ s, 0 < s → ∃ p, HasDerivAt H p s ∧ s * p ≤ 1/2 ∧
      s * (1 + s/v - d) * p ≤ H s + s / (2*v) - referenceEntropy v s - L (v/s)) :
    AntitoneOn (adjustedEntropy H L v d) (Ioi 0) := by
  have step (s : ℝ) (hs : 0 < s) :
      DifferentiableAt ℝ (adjustedEntropy H L v d) s ∧
      deriv (adjustedEntropy H L v d) s ≤ 0 := by
    obtain ⟨p, hp, bound, diff⟩ := flow s hs
    have h := adjusted_deriv (d := d) hL hv hs hp
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    linarith only [diff, mul_le_mul_of_nonneg_left bound hd]
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
  · exact fun x hx => (step x hx).1.continuousAt.continuousWithinAt
  · exact fun x hx => (step x (interior_subset hx)).1.differentiableWithinAt
  · exact fun x hx => (step x (interior_subset hx)).2

theorem gain_vanishing (hL : ContinuousOn L (Ici 0)) (hv : 0 < v) :
    Tendsto (fun T : ℝ => gain L (v / T)) atTop (𝓝 0) := by
  have hi : ContinuousOn L (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hL.mono Icc_subset_Ici_self
  have hg : ContinuousOn (gain L) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval (hi.integrableOn_compact isCompact_uIcc)
  have ht : Tendsto (fun T : ℝ => v / T) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hw : Tendsto (fun T : ℝ => v / T) atTop (𝓝[uIcc 0 1] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht, ?_⟩
    filter_upwards [eventually_ge_atTop v] with T hT
    have ht' := hv.trans_le hT
    rw [uIcc_of_le zero_le_one]
    exact ⟨(div_pos hv ht').le, (div_le_one ht').mpr hT⟩
  have hm := (hg 0 left_mem_uIcc).tendsto.comp hw
  simpa only [Function.comp_def, gain, intervalIntegral.integral_same] using hm

private theorem adjusted_at_infty (hL : ContinuousOn L (Ici 0)) (hv : 0 < v)
    (start : ∀ s, 0 < s → Real.log (s/v) / 2 - d/2 ≤ H s)
    (anti : AntitoneOn (adjustedEntropy H L v d) (Ioi 0)) (ht : 0 < t) :
    0 ≤ adjustedEntropy H L v d t := by
  have ht0 : Tendsto (fun T : ℝ => v / T) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht1 : Tendsto (fun T : ℝ => 1 + v / T) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using ht0.const_add 1
  have hlim : Tendsto (fun T : ℝ =>
      (1 + v/T) * (-(Real.log (1 + v/T) / 2)) - gain L (v/T)) atTop (𝓝 0) := by
    simpa only [Real.log_one, zero_div, neg_zero, mul_zero, sub_zero] using
      (ht1.mul (((ht1.log one_ne_zero).div_const 2).neg)).sub (gain_vanishing hL hv)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop t] with T hT
  have hT' := ht.trans_le hT
  apply le_trans _ (anti ht hT' hT)
  unfold adjustedEntropy
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : 1 + T/v = T/v * (1 + v/T) := by field_simp; ring
  rw [referenceEntropy, he, Real.log_mul (div_pos hT' hv).ne' (by positivity)]
  linarith only [start T hT']

/-- Integrate the entropy differential inequality backwards. The
hypotheses concern the normalized tilted entropy at positive times. -/
theorem renyi_profile_bound (hL : ContinuousOn L (Ici 0)) (hv : 0 < v) (hd : 0 ≤ d)
    (flow : ∀ s, 0 < s → ∃ p, HasDerivAt H p s ∧ s * p ≤ 1/2 ∧
      s * (1 + s/v - d) * p ≤ H s + s / (2*v) - referenceEntropy v s - L (v/s))
    (start : ∀ s, 0 < s → Real.log (s/v) / 2 - d/2 ≤ H s) (ht : 0 < t) :
    profile L v t - d/2 ≤ H t := by
  have h := adjusted_at_infty hL hv start (adjusted_antitone hL hv hd flow) ht
  have p : 0 < 1 + v / t := by positivity
  have e : (1 + v / t) * (t / (t + v)) = 1 := by field_simp
  unfold profile
  apply le_of_mul_le_mul_left _ p
  rw [mul_sub, mul_add, ← mul_assoc (1 + v / t) (t / (t + v)), e, one_mul]
  unfold adjustedEntropy at h
  linarith only [h]

#print axioms adjusted_antitone
#print axioms renyi_profile_bound

end
end IntegerLatticeTiles
