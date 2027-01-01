import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized moment along one segment of a unimodular zonotope.
The geometric work gives the profile and its strict weighted upper bound.
This file rules out the resulting local maximum by real differentiation. -/

namespace Slicing.Variation
open Real Set Filter
open scoped Topology
noncomputable section

def profile (a f r t : ℝ) : ℝ := a + t*(f+r*t)/(1+r*t)

def score (d a f r t : ℝ) : ℝ := d * log (profile a f r t) - log (1+r*t)

theorem profile_pos {a f r t : ℝ} (ha : 0 < a) (hf : 0 < f)
    (hr : 0 < r) (ht : 0 ≤ t) : 0 < profile a f r t := by
  unfold profile
  positivity

theorem profile_deriv (a f r t : ℝ) (h : 1+r*t ≠ 0) :
    HasDerivAt (profile a f r) (1 + (f-1)/(1+r*t)^2) t := by
  have l := (hasDerivAt_id' t).const_mul r
  have k := (((hasDerivAt_id' t).mul (l.const_add f)).div (l.const_add 1) h).const_add a
  refine k.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem score_deriv {d a f r t : ℝ} (ha : 0 < a) (hf : 0 < f)
    (hr : 0 < r) (ht : 0 ≤ t) :
    HasDerivAt (score d a f r)
      ((d*f-r*a+(2*d-r*a-f)*(r*t)+(d-1)*(r*t)^2) /
       ((1+r*t)^2 * profile a f r t)) t := by
  have h : 1+r*t ≠ 0 := by positivity
  have hp := (profile_pos ha hf hr ht).ne'
  have k := (((profile_deriv a f r t h).log hp).const_mul d).sub
    ((((hasDerivAt_id' t).const_mul r).const_add 1).log h)
  refine k.congr_deriv ?_
  field_simp
  unfold profile
  field_simp
  ring

theorem excludes_max {d a f r : ℝ} (hd : 1 < d) (ha : 0 < a)
    (hf : 0 < f) (hr : 0 < r) (low : f ≤ 2*d/(d+1)) :
    ¬ IsLocalMax (score d a f r) 0 := by
  intro hmax
  have hzero := hmax.hasDerivAt_eq_zero (score_deriv ha hf hr le_rfl)
  have hstat : d*f-r*a = 0 := by
    simpa [profile, div_eq_zero_iff, ha.ne'] using hzero
  have mono : StrictMonoOn (score d a f r) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · intro t ht
      exact (score_deriv ha hf hr ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      rw [(score_deriv (d:=d) ha hf hr ht.le).deriv, hstat, zero_add]
      have h1 : 0 ≤ 2*d-r*a-f := by
        have h := (le_div_iff₀ (by linarith only [hd] : 0 < d+1)).mp low
        linarith only [h,hstat]
      have h2 := sub_pos.mpr hd
      have h3 := profile_pos ha hf hr ht.le
      positivity
  change ∀ᶠ t in 𝓝 (0 : ℝ), score d a f r t ≤ score d a f r 0 at hmax
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hmax
  have hhalf : 0 < ε/2 := half_pos hε
  exact (not_le.mpr (mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hhalf.le) hhalf))
    (hb (by rw [Real.dist_eq, sub_zero, abs_of_pos hhalf]; exact half_lt_self hε))

/-- An actual family of moment profiles cannot have a common maximum
under the weighted estimate. The edge set need not be linearly independent. -/
theorem no_common_max {ι : Type*} [Fintype ι] {d a : ℝ}
    (hd : 1 < d) (ha : 0 < a) (w f r : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hf : ∀ i, 0 < f i) (hr : ∀ i, 0 < r i)
    (low : ∑ i, w i * f i < (2*d/(d+1)) * ∑ i, w i) :
    ¬ ∀ i, IsLocalMax (score d a (f i) (r i)) 0 := by
  intro h
  have high (i : ι) : 2*d/(d+1) ≤ f i :=
    le_of_not_ge fun hle => excludes_max hd ha (hf i) (hr i) hle (h i)
  rw [Finset.mul_sum] at low
  apply (not_le.mpr low)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm (2*d/(d+1))]
  exact mul_le_mul_of_nonneg_left (high i) (hw i).le

#print axioms profile_pos
#print axioms profile_deriv
#print axioms score_deriv
#print axioms excludes_max
#print axioms no_common_max
end
end Slicing.Variation
