import ScoreIdentity

/-!
Differentiate in the variance, a parameter that must stay positive.
The compact domination argument is local in this parameter. At the
end we recover the heat equation for the information function.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {t : ℝ}

theorem time_weight (ht : 0 < t) (y x : Fin n → ℝ) :
    HasDerivAt (fun s => weight s y x)
      (weight t y x * (distanceSq y x / (2*t^2))) t := by
  have h := (hasDerivAt_const t (-(distanceSq y x))).div
    ((hasDerivAt_id' t).const_mul 2) (show 2*t ≠ 0 by positivity)
  simp only [weight_eq]
  convert h.exp using 1
  field_simp
  ring

theorem weighted_moment (h : IsIntegerTile K) (t : ℝ) (y : Fin n → ℝ) :
    (∫ x in coordinates K, weight t y x * distanceSq y x) =
      normalizer K t y * moment K t y y := by
  unfold moment posteriorDensity
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div, mul_div_cancel₀ _ (normalizer_pos h _ _).ne']

theorem normalizer_time (h : IsIntegerTile K) (ht : 0 < t) (y : Fin n → ℝ) :
    HasDerivAt (fun s => normalizer K s y)
      (normalizer K t y * (moment K t y y / (2*t^2))) t := by
  let F := fun s => weight s y
  let G := fun s (x : Fin n → ℝ) => weight s y x * (distanceSq y x / (2*s^2))
  let S := Metric.closedBall t (t/2) ×ˢ coordinates K
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (coordinates_compact h)
  have pos (s : ℝ) (hs : s ∈ Metric.closedBall t (t/2)) : 0 < s := by
    rw [Metric.mem_closedBall,Real.dist_eq] at hs
    linarith [(abs_le.mp hs).1]
  have dc : Continuous (fun z : ℝ × (Fin n → ℝ) => distanceSq y z.2) :=
    (distanceSq_continuous y).comp continuous_snd
  have cg : ContinuousOn (fun z : ℝ × (Fin n → ℝ) => G z.1 z.2) S := by
    have np (z : ℝ × (Fin n → ℝ)) (hz : z ∈ S) : 2*z.1 ≠ 0 := by
      have := pos _ hz.1
      positivity
    have nq (z : ℝ × (Fin n → ℝ)) (hz : z ∈ S) : 2*z.1^2 ≠ 0 := by
      have := pos _ hz.1
      positivity
    exact (dc.neg.continuousOn.div
      (continuous_const.mul continuous_fst).continuousOn np).rexp.mul
        (dc.continuousOn.div (continuous_const.mul (continuous_fst.pow 2)).continuousOn nq)
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn cg
  have ci : Continuous (G t) := (weight_continuous t y).mul
    ((distanceSq_continuous y).div_const _)
  have hm : IntegrableOn (fun _ => M) (coordinates K) volume :=
    continuous_const.continuousOn.integrableOn_compact (coordinates_compact h)
  have hb : ∀ᵐ x ∂volume.restrict (coordinates K),
      ∀ s ∈ Metric.ball t (t/2), ‖G s x‖ ≤ M := by
    filter_upwards [ae_restrict_mem (coordinates_compact h).measurableSet] with x hx
    intro s h'
    exact hM (s,x) ⟨Metric.ball_subset_closedBall h', hx⟩
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => M) (half_pos ht)
    (Eventually.of_forall fun r => (weight_continuous r y).aestronglyMeasurable)
    ((weight_continuous t y).continuousOn.integrableOn_compact (coordinates_compact h))
    ci.aestronglyMeasurable hb hm
    (Eventually.of_forall fun x s hin =>
      time_weight (pos s (Metric.ball_subset_closedBall hin)) y x)).2
  have e : (∫ x in coordinates K, G t x) =
      normalizer K t y * (moment K t y y / (2*t^2)) := by
    simp_rw [G, ← mul_div_assoc, integral_div, weighted_moment h]
  rw [e] at hd
  exact hd

theorem information_time (h : IsIntegerTile K) (ht : 0 < t) (y : Fin n → ℝ) :
    HasDerivAt (fun s => information K s y)
      (n / (2*t) - moment K t y y / (2*t^2)) t := by
  have np : 2 * Real.pi * t ≠ 0 := by positivity
  have d := (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).log np).neg).div_const 2)
  have dd := (normalizer_time h ht y).log (normalizer_pos h t y).ne'
  simp only [information_eq h, amplitude, Real.log_exp]
  convert ((d.const_mul (n : ℝ)).neg).sub dd using 1
  rw [mul_div_cancel_left₀ _ (normalizer_pos h _ _).ne']
  field_simp
  ring

theorem information_heat_equation (h : IsIntegerTile K) (ht : 0 < t) (y : Fin n → ℝ) :
    HasDerivAt (fun s => information K s y)
      ((laplace (information K t) y - gradientSquare (information K t) y)/2) t := by
  convert information_time h ht y using 1
  rw [score_norm h,laplace_information h,moment_around_mean h t y y]
  ring

#print axioms information_heat_equation

end

end IntegerLatticeTiles
