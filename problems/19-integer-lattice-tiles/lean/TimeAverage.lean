import InterfaceBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import FlowLimits

section

/-!
Differentiate the average of the bounded information test over the
interfaces. Compactness of the tile makes the variance neighbourhood
and the integrable envelope independent of the starting point.
-/

open Set MeasureTheory Filter
namespace IntegerLatticeTiles
noncomputable section
open Slicing
namespace Clip

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {R t s : ℝ} (C : Clip)

def pointSpeed (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (x : Vect n) :=
  ∫ y, (pointFlow x).p t y * C.rateKernel (pointFlow x) K t y

theorem starting_measurable (h : IsIntegerTile K) (ht : 0 < t) :
    StronglyMeasurable (fun x => C.mean (pointFlow x) K t) := by
  have c : Continuous (fun z : Vect n × Vect n =>
      kernel t (z.2-z.1) * C.G (scaledInfo K t z.2)) :=
    ((kernel_continuous _).comp (continuous_snd.sub continuous_fst)).mul
      ((C.G_comp (scaled_continuous h t) (scaled_nonneg h ht)).comp continuous_snd)
  exact c.stronglyMeasurable.integral_prod_right'

theorem speed_measurable (h : IsIntegerTile K) (hr : extent K R) (ht : 0 < t) :
    StronglyMeasurable (C.pointSpeed K t) := by
  have cg := C.G_comp (scaled_continuous h t) (scaled_nonneg h ht)
  have cp := C.P_comp (scaled_continuous h t) (scaled_nonneg h ht)
  have d : Continuous (fun z : Vect n × Vect n => Flux (pointFlow z.1) t z.2) := by
    simp only [point_flux,distanceSq]
    fun_prop
  have c : Continuous (fun z : Vect n × Vect n =>
      (pointFlow z.1).p t z.2 * C.rateKernel (pointFlow z.1) K t z.2) := by
    have e := ((tile_caloric h hr).flux_continuous ht).comp
      (continuous_snd : Continuous (Prod.snd : Vect n × Vect n → Vect n))
    have q := cp.comp (continuous_snd : Continuous (Prod.snd : Vect n × Vect n → Vect n))
    have r := (scaled_continuous h t).comp
      (continuous_snd : Continuous (Prod.snd : Vect n × Vect n → Vect n))
    exact ((kernel_continuous t).comp (continuous_snd.sub continuous_fst)).mul
      ((d.mul (cg.comp continuous_snd)).neg.add (continuous_const.mul
        ((q.mul (e.div_const _)).sub (r.mul q))))
  exact c.stronglyMeasurable.integral_prod_right'

def speedMax (n : ℕ) (R t : ℝ) :=
  ∫ y : Vect n, C.rateMax n t * gaussianEnvelope R t y

theorem speed_bound (h : IsIntegerTile K) (hr : extent K R)
    (ht : 0 < t) (hs : t/2 ≤ s) (hu : s ≤ 2*t) {x : Vect n} (hx : x ∈ coordinates K) :
    ‖C.pointSpeed K s x‖ ≤ C.speedMax n R t := by
  have hp := (half_pos ht).trans_le hs
  have c := point_caloric hr hx
  apply le_trans (norm_integral_le_integral_norm _)
  apply integral_mono (C.rate_integral c h hr hp).norm
    ((envelope_integrable R ht).const_mul (C.rateMax n t))
  intro y
  change ‖(pointFlow x).p s y * C.rateKernel (pointFlow x) K s y‖ ≤
    C.rateMax n t * gaussianEnvelope R t y
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (c.pos _ hp _)]
  apply le_trans (mul_le_mul_of_nonneg_left (C.rate_bound c h hr ht hs y) (c.pos _ hp _).le)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (c.dom _ ht _ hs hu _) (C.rateMax_nonneg _ ht)

variable {k : ℕ} {J : Set (Eucl (k+1))} {z : Shift k}

theorem face_mean_integrable (A : Faces J) (hz : z ∈ A.indexes)
    (hr : extent J R) (ht : 0 < t) :
    Integrable (fun x => C.mean (pointFlow x) J t) (faceMeasure J z) := by
  letI := finite_faceMeasure A.tile (A.active hz)
  apply (integrable_const C.height).mono' (C.starting_measurable A.tile ht).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (face_compact A.tile z).measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact C.mean_bounds (point_caloric hr hx.1) A.tile ht

theorem speed_integrable (A : Faces J) (hz : z ∈ A.indexes)
    (hr : extent J R) (ht : 0 < t) :
    Integrable (C.pointSpeed J t) (faceMeasure J z) := by
  letI := finite_faceMeasure A.tile (A.active hz)
  apply (integrable_const (C.speedMax (k+1) R t)).mono'
    (C.speed_measurable A.tile hr ht).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (face_compact A.tile z).measurableSet] with x hx
  exact C.speed_bound A.tile hr ht (by linarith) (by linarith) hx.1

def faceMean (J : Set (Eucl (k+1))) (z : Shift k) (t : ℝ) :=
  ∫ x, C.mean (pointFlow x) J t ∂faceMeasure J z

def faceRate (J : Set (Eucl (k+1))) (z : Shift k) (t : ℝ) :=
  ∫ x, C.pointSpeed J t x ∂faceMeasure J z

theorem face_derivative (A : Faces J) (hz : z ∈ A.indexes) (hr : extent J R) (ht : 0 < t) :
    HasDerivAt (C.faceMean J z) (C.faceRate J z t) t := by
  letI := finite_faceMeasure A.tile (A.active hz)
  have he : ∀ᵐ x ∂faceMeasure J z, x ∈ coordinates J :=
    (show ∀ᵐ x ∂faceMeasure J z, x ∈ face J z from
      ae_restrict_mem (face_compact A.tile z).measurableSet).mono (fun _ hx => hx.1)
  have bd (u : ℝ) (hu : u ∈ Metric.ball t (t/2)) : t/2 ≤ u ∧ u ≤ 2*t := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    constructor <;> linarith
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := faceMeasure J z) (F := fun u x => C.mean (pointFlow x) J u)
    (F' := C.pointSpeed J) (bound := fun _ => C.speedMax (k+1) R t)
    (half_pos ht) ?_ (C.face_mean_integrable A hz hr ht)
    (C.speed_integrable A hz hr ht).aestronglyMeasurable
    (he.mono (fun x hx u hu => C.speed_bound A.tile hr ht (bd u hu).1 (bd u hu).2 hx))
    (integrable_const _) (he.mono (fun x hx u hu => C.mean_derivative
      (point_caloric hr hx) A.tile hr (Nat.succ_pos k) ((half_pos ht).trans_le (bd u hu).1)))).2
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact (C.starting_measurable A.tile hu).aestronglyMeasurable

def boundaryMean (A : Faces J) (t : ℝ) :=
  ∑ z ∈ A.indexes, C.faceMean J z t

def boundaryRate (A : Faces J) (t : ℝ) :=
  ∑ z ∈ A.indexes, C.faceRate J z t

theorem boundary_derivative (A : Faces J) (ht : 0 < t) :
    HasDerivAt (C.boundaryMean A) (C.boundaryRate A t) t := by
  obtain ⟨R,hr⟩ := bounded_extent A.tile
  exact HasDerivAt.sum (u := A.indexes) (A := fun z => C.faceMean J z)
    (A' := fun z => C.faceRate J z t) (fun z hz => C.face_derivative A hz hr ht)

theorem boundary_bounded (A : Faces J) (ht : 0 < t) :
    |C.boundaryMean A t| ≤ normalizedArea J * C.height := by
  obtain ⟨R,hr⟩ := bounded_extent A.tile
  rw [boundaryMean,← face_sum_real A.tile,Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro z hz
  letI := finite_faceMeasure A.tile (A.active hz)
  rw [faceMean,← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  calc
    _ ≤ ∫ _, C.height ∂faceMeasure J z := by
      apply integral_mono_ae (C.face_mean_integrable A hz hr ht).norm (integrable_const _)
      filter_upwards [ae_restrict_mem (face_compact A.tile z).measurableSet] with x hx
      rw [Real.norm_eq_abs]
      exact C.mean_bounds (point_caloric hr hx.1) A.tile ht
    _ = _ := by rw [faceMeasure,setIntegral_const,smul_eq_mul]; rfl

#print axioms boundary_derivative
#print axioms boundary_bounded

theorem surface_mean_upper (A : Faces J) (ht : 0 < t) :
    A.avg (C.surfaceDefect J t) ≤
      -t * C.boundaryRate A t + C.cap/(((k:ℝ)+1)*t) * normalizedArea J := by
  obtain ⟨R,hr⟩ := bounded_extent A.tile
  rw [Faces.avg,boundaryRate,← face_sum_real A.tile,Finset.mul_sum,Finset.mul_sum]
  change _ ≤ (∑ z ∈ A.indexes, -t * C.faceRate J z t) +
    ∑ z ∈ A.indexes, C.cap/(((k:ℝ)+1)*t) * ((area k) (face J z)).toReal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  letI := finite_faceMeasure A.tile (A.active hz)
  have hi : Integrable (C.surfaceDefect J t z) ((faceMeasure J z).prod volume) :=
    C.surface_ok A ht z hz
  have hs := (C.speed_integrable A hz hr ht).const_mul (-t)
  let d := C.cap/(((k:ℝ)+1)*t)
  rw [pairMeasure,integral_prod _ hi]
  calc
    _ ≤ ∫ x, -t * C.pointSpeed J t x + d ∂faceMeasure J z := by
      apply integral_mono_ae hi.integral_prod_left (hs.add (integrable_const _))
      filter_upwards [ae_restrict_mem (face_compact A.tile z).measurableSet] with x hx
      have hp := point_caloric hr hx.1
      have e := C.defect_bound hp A.tile hr (Nat.succ_pos k) ht
      rw [(C.mean_derivative hp A.tile hr (Nat.succ_pos k) ht).deriv,
          Nat.cast_succ] at e
      exact e
    _ = _ := by
      rw [integral_add hs (integrable_const d),integral_const_mul,faceRate,
          faceMeasure,setIntegral_const,smul_eq_mul,mul_comm _ d]
      rfl

#print axioms surface_mean_upper

end Clip
end

end IntegerLatticeTiles

end

section

/-!
A single bounded primitive of the two integrated heat-flow identities.
The error is explicit in dimension and variance. Keeping the variance
away from zero is needed only when making this error uniformly small.
-/

open MeasureTheory Set Real
namespace IntegerLatticeTiles
noncomputable section

open Slicing

theorem assembled_inequality {q R n c h t V S D X Y J : ℝ}
    (hq : 0 < q) (hR : 0 < R) (hc : 0 ≤ c)
    (bulk : 2*t*X + J ≤ V/q + 2*c/(n*t))
    (sides : R * V ≤ S + c * D + 3*c^2*h/t)
    (loss : D ≤ -t*Y + c/(n*t)*S) :
    t * (2*X + c/R*Y/q) + J ≤
      S/q/R + (2*c/(n*t) + c^2/(n*t)*(S/q)/R + 3*c^2*h/t/q/R) := by
  have b : V/q ≤ (S + c * (-t*Y + c/(n*t)*S) + 3*c^2*h/t)/R/q := by
    apply div_le_div_of_nonneg_right _ hq.le
    rw [le_div_iff₀' hR]
    exact sides.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left loss hc)) le_rfl)
  calc
    _ = 2*t*X + J + t*(c/R*Y/q) := by ring
    _ ≤ (S + c * (-t*Y + c/(n*t)*S) + 3*c^2*h/t)/R/q + 2*c/(n*t) + t*(c/R*Y/q) :=
      add_le_add (bulk.trans (add_le_add b le_rfl)) le_rfl
    _ = _ := by ring

namespace Clip

variable {k : ℕ} {K : Set (Eucl (k+1))} {t t₀ U : ℝ} (C : Clip)

def primitive (A : Faces K) (t : ℝ) :=
  2*C.mean (tileFlow K) K t + C.cap/sqrt 2 * C.boundaryMean A t / sqrt ((k:ℝ)+1)

def velocity (A : Faces K) (t : ℝ) :=
  2*deriv (C.mean (tileFlow K) K) t +
    C.cap/sqrt 2 * C.boundaryRate A t / sqrt ((k:ℝ)+1)

theorem primitive_derivative (A : Faces K) (ht : 0 < t) :
    HasDerivAt (C.primitive A) (C.velocity A t) t := by
  obtain ⟨R,hr⟩ := bounded_extent A.tile
  have m := C.mean_derivative (tile_caloric A.tile hr) A.tile hr (Nat.succ_pos k) ht
  unfold velocity
  rw [m.deriv]
  exact (m.const_mul _).add (((C.boundary_derivative A ht).const_mul _).div_const _)

def ceiling (U : ℝ) := 2*C.height + C.cap/sqrt 2 * U * C.height

theorem ceiling_nonneg (hU : 0 ≤ U) : 0 ≤ C.ceiling U := by
  have hh := C.height_nonneg
  have hc := C.cap_pos
  unfold ceiling
  positivity

theorem primitive_bounded (A : Faces K) (ht : 0 < t)
    (hU : normalizedArea K / sqrt ((k:ℝ)+1) ≤ U) :
    |C.primitive A t| ≤ C.ceiling U := by
  obtain ⟨R,hr⟩ := bounded_extent A.tile
  have hc := C.cap_pos
  have hu : 0 ≤ C.cap / sqrt 2 := by positivity
  unfold primitive ceiling
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_of_nonneg hu,abs_of_nonneg (sqrt_nonneg _)]
  apply add_le_add (mul_le_mul_of_nonneg_left (C.mean_bounds
    (tile_caloric A.tile hr) A.tile ht) (by norm_num))
  calc
    _ ≤ C.cap / sqrt 2 * (normalizedArea K * C.height) / sqrt ((k:ℝ)+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (C.boundary_bounded A ht) hu) (sqrt_nonneg _)
    _ = C.cap/sqrt 2 * (normalizedArea K / sqrt ((k:ℝ)+1)) * C.height := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hu) C.height_nonneg
def errorAt (U q t : ℝ) :=
  2*C.cap/(q*t) + C.cap^2/(q*t)*U/sqrt 2 + 3*C.cap^2*amplitude t/t/q/sqrt 2

theorem upper_error {n q S : ℝ} (hq : 0 < q) (hn : q ≤ n)
    (hs : S/q ≤ U) (hU : 0 ≤ U) (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    2*C.cap/(n*t) + C.cap^2/(n*t)*(S/q)/sqrt 2 +
      3*C.cap^2*amplitude t/t/q/sqrt 2 ≤ C.errorAt U q t₀ := by
  have ha : amplitude t ≤ amplitude t₀ := by
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact neg_le_neg (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left ht (by positivity)))
  have hc := C.cap_pos
  have hp := h₀.trans_le ht
  have pn := hq.trans_le hn
  have hq' : q*t₀ ≤ n*t := mul_le_mul hn ht h₀.le pn.le
  unfold errorAt
  refine add_le_add (add_le_add (div_le_div_of_nonneg_left (by positivity)
    (by positivity) hq') ?_) ?_
  · apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hq') hU)
  · apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply div_le_div_of_nonneg_right _ hq.le
    have h := amplitude_pos t₀
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha
      (by positivity)) hp.le).trans (div_le_div_of_nonneg_left
        (by positivity) h₀ ht)

theorem derivative_bound (A : Faces K) (hU : 0 ≤ U)
    (hs : normalizedArea K / sqrt ((k:ℝ)+1) ≤ U) (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    t * C.velocity A t + (∫ y, C.bulk K t y) ≤
      normalizedArea K / sqrt ((k:ℝ)+1) / sqrt 2 + C.errorAt U (sqrt ((k:ℝ)+1)) t₀ := by
  have hp := h₀.trans_le ht
  have hq : 0 < sqrt ((k:ℝ)+1) := by positivity
  have hqn : sqrt ((k:ℝ)+1) ≤ (k:ℝ)+1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact (assembled_inequality hq (show 0 < sqrt 2 by positivity) C.cap_pos.le
    (C.bulk_upper A hp) (C.average_pair A hp) (C.surface_mean_upper A hp)).trans
      (add_le_add le_rfl (C.upper_error hq hqn hs hU h₀ ht))

#print axioms primitive_derivative
#print axioms derivative_bound

end Clip
end

end IntegerLatticeTiles

end

section

/-!
Uniform estimates on a fixed variance interval. The parameter of the
tilted density is chosen afresh at each point of the interval.
-/

open Set MeasureTheory Filter Real
open scoped Topology
namespace IntegerLatticeTiles
noncomputable section

open Slicing

theorem scaled_tilt_bound {n B t U S z : ℝ} (hn : 0 < n) (hB : 0 < B)
    (ht : 0 < t) (hn' : 1 ≤ B*n*t) (hS : S/sqrt n ≤ U) (hU : 0 ≤ U)
    (hz : z ≤ (1+1/(B*n*t))*S*sqrt (1/(B*n*t)*t)) :
    2*z ≤ 4*U/sqrt B := by
  have he : 1/(B*n*t)*t = 1/(B*n) := by
    field_simp
    exact mul_comm _ _
  have hd : 1/(B*n*t) ≤ 1 := (div_le_one (by positivity)).mpr hn'
  rw [he,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one,Real.sqrt_mul hB.le] at hz
  have he' : (1+1/(B*n*t))*S*(1/(sqrt B*sqrt n)) =
      (1+1/(B*n*t))*(S/sqrt n)/sqrt B := by ring
  rw [he'] at hz
  have hu : (1+1/(B*n*t))*(S/sqrt n) ≤ 2*U := by
    apply (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 1+1/(B*n*t))).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hd]) hU
  calc
    _ ≤ 2 * (2*U/sqrt B) := mul_le_mul_of_nonneg_left
      (hz.trans (div_le_div_of_nonneg_right hu (sqrt_nonneg _))) (by norm_num)
    _ = _ := by ring

theorem small_tail_mono {n t t₀ δ : ℝ} (hn : 0 ≤ n) (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    exp (-n * (δ*t)^2/2) ≤ exp (-n * (δ*t₀)^2/2) := by
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hn)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le ht 2) (sq_nonneg _)

namespace Clip

variable {k : ℕ} {J : Set (Eucl (k+1))} {U B T t t₀ δ : ℝ} (C : Clip)

def floorWeight (B : ℝ) := C.level * (1 - 2*B/C.b)

theorem floor_nonneg (hb : 2*B < C.b) : 0 ≤ C.floorWeight B :=
  mul_nonneg C.level_pos.le (sub_nonneg.mpr ((div_le_one (C.pos.trans C.lt)).mpr hb.le))

theorem uniform_lower (A : Faces J) (hU : 0 ≤ U)
    (hs : normalizedArea J / sqrt ((k:ℝ)+1) ≤ U) (h₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hδ : 0 < δ) (hB : C.a < B) (hb : 2*B < C.b)
    (hn : 1 ≤ B*((k:ℝ)+1)*t₀) (margin : (C.a+δ)*t ≤ entropyProfile t) :
    C.floorWeight B * (1 - 4*U/sqrt B) -
      C.floorWeight B * exp (-((k:ℝ)+1) * (δ*t₀)^2/2) ≤ ∫ y, C.bulk J t y := by
  have hp := h₀.trans_le ht
  have hBp := C.pos.trans hB
  have e := C.bulk_lower A.tile (Nat.succ_pos k) hp hδ hB hb margin
  rw [Nat.cast_succ] at e
  have hn' : 1 ≤ B*((k:ℝ)+1)*t :=
    hn.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hl := A.tilt_loss (show 0 < 1/(B*((k:ℝ)+1)*t) by positivity) hp
  have ht' := scaled_tilt_bound (by positivity) hBp hp hn' hs hU hl
  have hx := small_tail_mono (δ := δ) (show 0 ≤ (k:ℝ)+1 by positivity) h₀ ht
  apply le_trans _ e
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (C.floor_nonneg hb)
  linarith only [ht',hx]

def remainder (B δ U t₀ n : ℝ) :=
  C.errorAt U (sqrt n) t₀ + C.floorWeight B * exp (-n * (δ*t₀)^2/2)

theorem uniform_flow (A : Faces J) (hU : 0 ≤ U)
    (hs : normalizedArea J / sqrt ((k:ℝ)+1) ≤ U) (h₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hδ : 0 < δ) (hB : C.a < B) (hb : 2*B < C.b)
    (hn : 1 ≤ B*((k:ℝ)+1)*t₀) (margin : (C.a+δ)*t ≤ entropyProfile t) :
    t * C.velocity A t + C.floorWeight B * (1 - 4*U/sqrt B) ≤
      normalizedArea J / sqrt ((k:ℝ)+1) / sqrt 2 + C.remainder B δ U t₀ ((k:ℝ)+1) := by
  have h₁ := C.derivative_bound A hU hs h₀ ht
  have h₂ := C.uniform_lower A hU hs h₀ ht hδ hB hb hn margin
  unfold remainder
  linarith only [h₁,h₂]

theorem small_remainder (B U : ℝ) (hδ : 0 < δ) (h₀ : 0 < t₀) :
    Tendsto (C.remainder B δ U t₀) atTop (𝓝 0) := by
  have hq : Tendsto Real.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop (r^2)] with x hx
    exact (le_abs_self r).trans ((Real.sqrt_sq_eq_abs r).symm.le.trans (Real.sqrt_le_sqrt hx))
  have hd : Tendsto (fun n => sqrt n * t₀) atTop atTop := hq.atTop_mul_const h₀
  have e₁ : Tendsto (fun n => 2*C.cap/(sqrt n*t₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have e₂ : Tendsto (fun n => C.cap^2/(sqrt n*t₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have e₃ : Tendsto (fun n => 3*C.cap^2*amplitude t₀/t₀/sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  have he : Tendsto (fun n : ℝ => -n * (δ*t₀)^2/2) atTop atBot :=
    (tendsto_neg_atTop_atBot.atBot_mul_const (by positivity)).atBot_div_const (by norm_num)
  have e₄ := (Real.tendsto_exp_atBot.comp he).const_mul (C.floorWeight B)
  simpa only [zero_mul,zero_div,add_zero,mul_zero,Function.comp_def,remainder,errorAt]
    using (((e₁.add ((e₂.mul_const U).div_const (sqrt 2))).add (e₃.div_const (sqrt 2))).add e₄)

end Clip

theorem tile_flow_condition
    (K : (k : ℕ) → Set (EuclideanSpace ℝ (Fin (k+1)))) (hK : ∀ k, IsIntegerTile (K k))
    (a T δ : ℝ) (ha : 0 < a) (_hT : 0 < T) (hδ : 0 < δ)
    (margin : ∀ t : ℝ, 0 < t → t ≤ T → (a+δ)*t ≤ entropyProfile t) :
    Condition K a T := by
  let U := sqrt (2*a) * sqrt 2
  have hU : 0 < U := by unfold U; positivity
  refine ⟨4*U,by positivity,?_⟩
  intro B hB b hb
  let C : Clip := ⟨a,b,ha,by linarith only [ha,hB,hb]⟩
  refine ⟨C.ceiling U,C.ceiling_nonneg hU.le,?_⟩
  intro t₀ h₀ _ ε hε
  have hn : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ))
    · exact fun k => le_add_of_nonneg_right zero_le_one
    · exact tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => B*((k:ℝ)+1)*t₀) atTop atTop :=
    (hn.const_mul_atTop (ha.trans hB)).atTop_mul_const h₀
  have he := (C.small_remainder B U hδ h₀).comp hn
  filter_upwards [hs.eventually (eventually_ge_atTop 1),he.eventually (Iio_mem_nhds hε)]
    with k hn' he'
  by_cases harea : normalizedArea (K k) / sqrt ((k:ℝ)+1) ≤ U
  · obtain ⟨A⟩ := faces_exist (hK k)
    refine ⟨C.primitive A,?_⟩
    intro t ht
    have hp := h₀.trans_le ht.1
    refine ⟨C.primitive_bounded A hp harea,C.velocity A t,C.primitive_derivative A hp,?_⟩
    exact (C.uniform_flow A hU.le harea h₀ ht.1 hδ hB hb hn' (margin t hp ht.2)).trans
      (add_le_add le_rfl (le_of_lt he'))
  -- Above the cutoff the surface term alone dominates the desired floor.
  · refine ⟨fun _ => 0,?_⟩
    intro t _
    refine ⟨by rw [abs_zero]; exact C.ceiling_nonneg hU.le,0,hasDerivAt_const t 0,?_⟩
    rw [mul_zero,zero_add]
    have hp := ha.trans hB
    have hs' : C.level ≤ normalizedArea (K k) / sqrt ((k:ℝ)+1) / sqrt 2 := by
      rw [le_div_iff₀ (by positivity : 0 < sqrt 2)]
      exact (lt_of_not_ge harea).le
    have hpos := C.pos.trans C.lt
    apply le_trans _ (le_add_of_nonneg_right hε.le)
    change C.floorWeight B * (1 - 4*U/sqrt B) ≤ _
    apply le_trans (mul_le_of_le_one_right (C.floor_nonneg hb)
      (sub_le_self _ (by positivity)))
    exact (mul_le_of_le_one_right C.level_pos.le
      (sub_le_self _ (by positivity : 0 ≤ 2*B/C.b))).trans hs'

#print axioms tile_flow_condition
end

end IntegerLatticeTiles

end
