import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mean increments of a convex function on dilates.
The application uses the uniform measure of a symmetric body with
interior, and the lower quantiles of a scalar statistic. -/

namespace Slicing.Flat
open MeasureTheory Set Filter
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem center_min {f : E → ℝ} (hf : ConvexOn ℝ univ f)
    (he : ∀ x, f (-x) = f x) (x : E) : f 0 ≤ f x := by
  have h := hf.2 (mem_univ x) (mem_univ (-x)) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [smul_neg, add_neg_cancel, he, smul_eq_mul] at h
  linarith only [h]

theorem growth {f : E → ℝ} (hf : ConvexOn ℝ univ f)
    {s : ℝ} (hs : 1 ≤ s) (x : E) :
    s * (f x - f 0) ≤ f (s • x) - f 0 := by
  have hp : 0 < s := by linarith
  have ht := (div_le_one hp).mpr hs
  have h := hf.2 (mem_univ (s • x)) (mem_univ (0:E))
    (show (0:ℝ) ≤ 1/s by positivity)
    (sub_nonneg.mpr ht) (by ring)
  rw [smul_smul, one_div, inv_mul_cancel₀ hp.ne', one_smul, smul_zero, add_zero,
    smul_eq_mul, smul_eq_mul] at h
  have step := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul,
    ← mul_assoc, mul_sub, mul_inv_cancel₀ hp.ne'] at step
  linarith only [step]

variable [FiniteDimensional ℝ E] [MeasurableSpace E]
variable {μ : Measure E} [IsFiniteMeasure μ]

/-- Every ray can be observed through a dilation of the support. -/
def SeesRays (μ : Measure E) : Prop :=
  ∀ z : E, ∃ (x : E) (t : ℝ), 1 ≤ t ∧ t • x = z ∧
    ∀ U : Set E, IsOpen U → x ∈ U → 0 < μ U

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem sees_of_ball {r : ℝ} (hr : 0 < r)
    (hb : ∀ x : E, ‖x‖ < r → ∀ U : Set E, IsOpen U → x ∈ U → 0 < μ U) :
    SeesRays μ := by
  intro z
  let t := 1 + ‖z‖ / r
  have ht : 1 ≤ t := by
    have := div_nonneg (norm_nonneg z) hr.le
    unfold t
    linarith
  have hp : 0 < t := by linarith
  refine ⟨t⁻¹ • z, t, ht, ?_, hb _ ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
    apply (div_lt_iff₀ hp).mpr
    unfold t
    field_simp
    nlinarith

/-- It suffices to bound the mean increase between each pair of
concentric dilates of ratio two. -/
theorem bounded_increments {f : E → ℝ} (hf : ConvexOn ℝ univ f)
    (he : ∀ x, f (-x) = f x) (support : SeesRays μ)
    (hi : ∀ t : ℝ, 1 ≤ t → Integrable (fun x => f (t • x)) μ)
    {C : ℝ} (step : ∀ t : ℝ, 1 ≤ t →
      (∫ x, f ((2*t) • x) ∂μ) - (∫ x, f (t • x) ∂μ) ≤ C) (z : E) :
    f z = f 0 := by
  obtain ⟨x,t,ht,hx,live⟩ := support z
  let D := fun (u : ℝ) (w : E) => f (u • w) - f 0
  have di (u) (hu : 1 ≤ u) : Integrable (D u) μ :=
    (hi u hu).sub (integrable_const _)
  have upper (u : ℝ) (hu : 1 ≤ u) : (∫ w, D u w ∂μ) ≤ C := by
    have hi' := hi (2*u) (by linarith)
    have d : ∀ w : E, D u w ≤ f ((2*u) • w) - f (u • w) := by
      intro w
      change f (u • w) - f 0 ≤ _
      have h := growth hf (show (1:ℝ) ≤ 2 by norm_num) (u • w)
      rw [mul_smul]
      linarith only [h]
    have h := integral_mono (di u hu) (hi'.sub (hi u hu)) d
    simp only [Pi.sub_apply, integral_sub hi' (hi u hu)] at h
    exact h.trans (step u hu)
  by_contra hz
  have hp : 0 < ∫ w, D t w ∂μ := by
    have hpos : 0 ≤ D t := fun w => sub_nonneg.mpr (center_min hf he (t • w))
    apply (integral_pos_iff_support_of_nonneg hpos (di t ht)).mpr
    have hcont : Continuous (D t) :=
      (hf.locallyLipschitz.continuous.comp (continuous_const.smul continuous_id)).sub
        continuous_const
    apply live _ hcont.isOpen_support
    change f (t • x) - f 0 ≠ 0
    rw [hx]
    exact sub_ne_zero.mpr hz
  let I := ∫ w, D t w ∂μ
  have hI : 0 < I := hp
  have hc : 0 ≤ C := hp.le.trans (upper t ht)
  let s := 1 + C / I
  have hs : 1 ≤ s := by
    unfold s
    linarith only [div_nonneg hc hI.le]
  have hst : 1 ≤ s*t := one_le_mul_of_one_le_of_one_le hs ht
  have point (w : E) : s * D t w ≤ D (s*t) w := by
    dsimp only [D]
    rw [mul_smul]
    exact growth hf hs (t • w)
  have h := integral_mono ((di t ht).const_mul s) (di (s*t) hst) point
  have h' : s * I ≤ C := by
    simpa only [integral_const_mul, I] using h.trans (upper _ hst)
  have hmul : s * I = I + C := by
    unfold s
    rw [add_mul,one_mul,div_mul_cancel₀ _ hI.ne']
  linarith only [hI, hmul, h']

/-- A family of even convex profiles is constant almost surely in
the profile parameter at each fixed center if its mean has bounded
increments. In particular this applies to lower quantiles. -/
theorem constant_profiles {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (f : E → Ω → ℝ) (support : SeesRays μ)
    (hc : ∀ w, ConvexOn ℝ univ (fun x => f x w))
    (he : ∀ x w, f (-x) w = f x w) (fi : ∀ x, Integrable (f x) ν)
    (hi : ∀ t : ℝ, 1 ≤ t → Integrable (fun x => ∫ w, f (t • x) w ∂ν) μ)
    {C : ℝ} (step : ∀ t : ℝ, 1 ≤ t →
      (∫ x, ∫ w, f ((2*t) • x) w ∂ν ∂μ) - (∫ x, ∫ w, f (t • x) w ∂ν ∂μ) ≤ C)
    (z : E) : f z =ᵐ[ν] f 0 := by
  let g := fun x => ∫ w, f x w ∂ν
  have conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have cmp (w : Ω) : f (a • x + b • y) w ≤ a * f x w + b * f y w :=
      (hc w).2 (mem_univ x) (mem_univ y) ha hb hab
    have h := integral_mono (fi _) (((fi x).const_mul a).add ((fi y).const_mul b)) cmp
    simpa only [g, smul_eq_mul, Pi.add_apply,
      integral_add ((fi x).const_mul a) ((fi y).const_mul b), integral_const_mul] using h
  have ge (x : E) : g (-x) = g x := by
    exact integral_congr_ae (ae_of_all _ (he x))
  have eq : g z = g 0 := bounded_increments conv ge support hi step z
  have point : f 0 ≤ᵐ[ν] f z := ae_of_all _ fun w =>
    center_min (hc w) (fun x => he x w) z
  exact ((integral_eq_iff_of_ae_le (fi 0) (fi z) point).mp eq.symm).symm

#print axioms center_min
#print axioms growth
#print axioms sees_of_ball
#print axioms bounded_increments
#print axioms constant_profiles

end
end Slicing.Flat
