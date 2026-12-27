import InterfaceIntegrals
import FlowTests
import HeatMass
import RenyiMass
import MomentBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import InformationTail

section

/-!
Integrate a bounded test vector against the outward normal and a
translated Gaussian. This transfers an average on the boundary to
an integral against the density of the noisy tile.
-/

open Set MeasureTheory Filter
namespace IntegerLatticeTiles
noncomputable section

variable {n : ℕ}

theorem ip_le_norm {u v : Vect n} {r : ℝ} (hr : 0 < r)
    (hu : ip u u ≤ r^2) (hv : ip v v = 1) : |ip u v| ≤ r := by
  have he := ip_abs u (r • v)
  rw [ip_comm u (r • v),ip_smul,ip_comm v u,ip_mul,hv,abs_mul,abs_of_pos hr] at he
  apply le_of_mul_le_mul_left _ hr
  linarith only [hu,he]

theorem continuous_ip {α : Type} [TopologicalSpace α] {f g : α → Vect n}
    (cf : Continuous f) (cg : Continuous g) :
    Continuous (fun z => ip (f z) (g z)) :=
  continuous_finset_sum _ (fun i _ =>
    ((continuous_apply i).comp cf).mul ((continuous_apply i).comp cg))

theorem continuous_scoreVec {K : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsIntegerTile K) (t : ℝ) : Continuous (scoreVec K t) :=
  continuous_pi fun i => score_continuous h t i

namespace Slicing
namespace Faces

variable {k : ℕ} {K : Set (Eucl (k+1))} (A : Faces K)
    {r t : ℝ} {f : Vec (k+1) → Vec (k+1)}

def boundaryTest (A : Faces K) (t : ℝ) (f : Vec (k+1) → Vec (k+1)) : Test k :=
  fun z p => density t z p * ip (f p.2) (coord _ (A.N z))

theorem norm_normal {z : Shift k} (hz : z ∈ A.indexes) :
    ip (coord _ (A.N z)) (coord _ (A.N z)) = 1 := by
  rw [ip_square]
  exact unit_sq _ (A.normal z (A.active hz)).1

theorem bounded_flux (hr : 0 < r) (hf : ∀ y, ip (f y) (f y) ≤ r^2)
    {z : Shift k} (hz : z ∈ A.indexes) (t : ℝ) (p : Pair k) :
    |A.boundaryTest t f z p| ≤ r * density t z p := by
  rw [boundaryTest,abs_mul,abs_of_pos (density_positive t z p),mul_comm r]
  exact mul_le_mul_of_nonneg_left (ip_le_norm hr (hf _) (A.norm_normal hz))
    (density_positive t z p).le

theorem flux_ok (hr : 0 < r) (ht : 0 < t) (cf : Continuous f)
    (hf : ∀ y, ip (f y) (f y) ≤ r^2) :
    A.admissible (A.boundaryTest t f) := by
  apply A.dominated_ok ht (B := r)
  · intro z
    have h : Continuous (density t z) :=
      (kernel_continuous t).comp (continuous_snd.sub continuous_fst)
    exact h.mul (continuous_ip (cf.comp continuous_snd) continuous_const)
  · exact fun _ hz p => A.bounded_flux hr hf hz t p

theorem flux_upper (hr : 0 < r) (ht : 0 < t) (cf : Continuous f)
    (hf : ∀ y, ip (f y) (f y) ≤ r^2) :
    A.avg (A.boundaryTest t f) ≤ r * normalizedArea K := by
  rw [← A.total_density ht,← A.avg_scale]
  exact A.avg_mono (A.flux_ok hr ht cf hf) (A.scale_ok _ (A.density_ok ht))
    (fun _ hz p => (le_abs_self _).trans (A.bounded_flux hr hf hz t p))

theorem flux_point (t : ℝ) (f : Vec (k+1) → Vec (k+1)) (y : Vec (k+1)) :
    ∑ z ∈ A.indexes, ∫ x, A.boundaryTest t f z (x,y) ∂faceMeasure K z =
      heatDensity K t y * ip (f y) (scoreVec K t y) := by
  have e (z : Shift k) :
      (∫ x, A.boundaryTest t f z (x,y) ∂faceMeasure K z) =
      ∑ i, f y i * (A.N z i * surfaceKernel K t y z) := by
    unfold boundaryTest density
    simp only [integral_mul_const,ip]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change surfaceKernel K t y z * (f y i * A.N z i) = _
    ring
  simp_rw [e]
  rw [Finset.sum_comm,ip,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  change f y i * (∑ z ∈ A.indexes, A.N z i * ∫ x in face K z, kernel t (y-x) ∂area k) =
    heatDensity K t y * (f y i * ((y i - posteriorMean K t y i)/t))
  rw [A.gaussian_flux]
  ring

theorem flux_formula (ht : 0 < t) (cf : Continuous f) (hr : 0 < r)
    (hf : ∀ y, ip (f y) (f y) ≤ r^2) :
    A.avg (A.boundaryTest t f) =
      ∫ y, heatDensity K t y * ip (f y) (scoreVec K t y) := by
  rw [A.avg_y (A.flux_ok hr ht cf hf)]
  simp_rw [A.flux_point]

include A in
theorem flux_integrable (ht : 0 < t) (cf : Continuous f) (hr : 0 < r)
    (hf : ∀ y, ip (f y) (f y) ≤ r^2) :
    Integrable (fun y => heatDensity K t y * ip (f y) (scoreVec K t y)) := by
  simp_rw [← A.flux_point]
  exact A.avg_y_integrable (A.flux_ok hr ht cf hf)

#print axioms flux_formula
end Faces
end Slicing

end

end IntegerLatticeTiles

end

section

/-!
At an interior point of the tile the omitted Gaussian mass tends to
zero. Integration over the tile recovers the variance-zero endpoint
of every tilted mass with positive tilt.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {t l : ℝ}

private theorem doubles (ht : 0 < t) :
    amplitude t = Real.exp (Real.log 2 / 2) * amplitude (2*t) := by
  rw [amplitude,amplitude,← Real.exp_add,
    show 2*Real.pi*(2*t) = 2 * (2*Real.pi*t) by ring,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
  congr 1
  ring

private theorem outside_kernel {r : ℝ} (hr : 0 < r) (ht : 0 < t)
    (y x : Fin n → ℝ) (h : r ≤ dist x y) :
    kernel t (x-y) ≤
    ((Real.exp (Real.log 2/2))^n * (4*t/(r^2))) * kernel (2*t) (x-y) := by
  have hsq : r^2 ≤ distanceSq y x := by
    by_contra! hn
    let q := Real.sqrt (distanceSq y x)
    have hq : q < r := (Real.sqrt_lt (distance_nonneg y x) hr.le).mpr hn
    have hd : dist x y ≤ q := by
      rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      rw [Pi.sub_apply,Real.norm_eq_abs]
      exact (Real.le_sqrt (abs_nonneg _) (distance_nonneg _ _)).mpr (by
        rw [sq_abs]
        exact Finset.single_le_sum (f := fun j => (x j-y j)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact (not_lt.mpr h) (hd.trans_lt hq)
  have ha : Real.exp (-(distanceSq y x)/(4*t)) ≤ 4*t/r^2 := by
    have hp : 0 < r^2 := by positivity
    rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀' (Real.exp_pos _),
      ← mul_div_assoc,le_div_iff₀ hp,one_mul]
    have hx := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (distanceSq y x/(4*t))) (show 0 ≤ 4*t by positivity)
    rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at hx
    linarith only [hsq,ht,hx]
  change amplitude t^n * weight t y x ≤ _ * (amplitude (2*t)^n * weight (2*t) y x)
  rw [weight_eq,weight_eq,doubles ht,mul_pow,
      show -(distanceSq y x)/(2*t) =
        -(distanceSq y x)/(4*t) + -(distanceSq y x)/(2*(2*t)) by ring,Real.exp_add]
  have le := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (Real.exp_pos (-(distanceSq y x)/(2*(2*t)))).le)
    (mul_nonneg (pow_pos (Real.exp_pos (Real.log 2/2)) n).le
      (pow_pos (amplitude_pos (2*t)) n).le)
  exact le.trans (le_of_eq (by ring))

theorem heat_zero_interior (h : IsIntegerTile K) {y : Fin n → ℝ}
    (hy : y ∈ interior (coordinates K)) :
    Tendsto (fun t => heatDensity K t y) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have he : Tendsto (fun t : ℝ => 1 - (Real.exp (Real.log 2/2))^n * (4*t/r^2))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((((h0.const_mul 4).div_const (r^2)).const_mul
      ((Real.exp (Real.log 2/2))^n)).const_sub 1)
  apply he.squeeze' tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    let D := (Real.exp (Real.log 2/2))^n * (4*t/r^2)
    have unit {s : ℝ} (hs : 0 < s) : (∫ x, kernel s (x-y)) = 1 :=
      kernel_translate hs y
    have hg {s : ℝ} (hs : 0 < s) : Integrable (fun x => kernel s (x-y)) :=
      Integrable.of_integral_ne_zero ((unit hs).trans_ne one_ne_zero)
    have mm := (coordinates_compact h).measurableSet
    have ht' : 0 < 2*t := by positivity
    have le : (∫ x in (coordinates K)ᶜ, kernel t (x-y)) ≤ D := by
      calc
        _ ≤ ∫ x in (coordinates K)ᶜ, D * kernel (2*t) (x-y) := by
          apply setIntegral_mono_on (hg ht).integrableOn
            ((hg ht').const_mul _).integrableOn mm.compl
          intro x hx
          exact outside_kernel hr ht y x (le_of_not_gt (fun hlt =>
            hx (hb (Metric.mem_ball.mpr hlt))))
        _ ≤ ∫ x, D * kernel (2*t) (x-y) :=
          setIntegral_le_integral ((hg ht').const_mul _) (Eventually.of_forall fun x =>
            mul_nonneg (by unfold D; positivity) (kernel_pos _ _).le)
        _ = D := by rw [integral_const_mul,unit ht',mul_one]
    have eq := integral_add_compl mm (hg ht)
    rw [unit ht] at eq
    rw [heat_eq]
    simp_rw [kernel_symm t y]
    change 1-D ≤ _
    linarith only [eq,le]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact heat_le_one h ht y

theorem mass_zero (h : IsIntegerTile K) (hl : 0 < l) :
    Tendsto (mass K l) (𝓝[>] 0) (𝓝 1) := by
  have hc := coordinates_compact h
  have fi : IntegrableOn (fun _ => (1:ℝ)) (coordinates K) volume :=
    continuous_const.continuousOn.integrableOn_compact hc
  have ha : ∀ᵐ y ∂volume.restrict (coordinates K), y ∈ interior (coordinates K) := by
    have he : ∀ᵐ y ∂volume, y ∉ frontier (coordinates K) :=
      ae_iff.mpr (by simpa using (coordinates_convex h).addHaar_frontier volume)
    filter_upwards [ae_restrict_mem hc.measurableSet,ae_restrict_of_ae he] with y hy hn
    by_contra hi
    exact hn ⟨subset_closure hy,hi⟩
  have hb : Tendsto (fun t => ∫ y in coordinates K, tilt K l t y) (𝓝[>] 0) (𝓝 1) := by
    have hlim : ∀ᵐ y ∂volume.restrict (coordinates K),
        Tendsto (fun t => tilt K l t y) (𝓝[>] 0) (𝓝 1) := by
      filter_upwards [ha] with y hy
      simpa only [tilt,Real.one_rpow] using
        (heat_zero_interior h hy).rpow_const (p := 1+l) (Or.inl one_ne_zero)
    have hl' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ y ∂volume.restrict (coordinates K),
        ‖tilt K l t y‖ ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply Eventually.of_forall
      intro y
      rw [Real.norm_eq_abs,abs_of_pos (tilt_pos h _ _ _)]
      exact (tilt_le h hl ht y).trans (heat_le_one h ht y)
    have hv := tendsto_integral_filter_of_dominated_convergence
      (F := tilt K l) (f := fun _ => 1) (fun _ => 1)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (tilt_measurable h l ht).restrict)
      hl' fi hlim
    rwa [tile_average h] at hv
  have top : ∀ᶠ t : ℝ in 𝓝[>] 0, mass K l t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (integral_mono (tilt_integrable h hl ht) (heat_integrable h ht)
      (tilt_le h hl ht)).trans (heat_unit h ht).le
  apply hb.squeeze' tendsto_const_nhds _ top
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact setIntegral_le_integral (tilt_integrable h hl ht)
    (Eventually.of_forall fun y => (tilt_pos h _ _ y).le)

#print axioms heat_zero_interior
#print axioms mass_zero

end

end IntegerLatticeTiles

end

section

/-!
A second use of the boundary flux controls the upper tail of the
scaled information. We may discard the numerical factor 1/√e in
the manuscript's estimate.
-/

open Set MeasureTheory Filter
open scoped Topology

namespace IntegerLatticeTiles
noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {l t : ℝ}

def tiltVector (K : Set (EuclideanSpace ℝ (Fin n))) (l t : ℝ) (y : Vect n) :=
  Real.exp (-(l * information K t y)) • scoreVec K t y

theorem tiltVector_cont (h : IsIntegerTile K) (l t : ℝ) :
    Continuous (tiltVector K l t) :=
  (continuous_const.mul (continuous_info h t)).neg.rexp.smul (continuous_scoreVec h t)

theorem tiltVector_size (h : IsIntegerTile K) (hl : 0 < l) (ht : 0 < t) (y : Vect n) :
    ip (tiltVector K l t y) (tiltVector K l t y) ≤
      (Real.sqrt (l*t))⁻¹ ^ 2 := by
  let L := information K t y
  have h1 : l * (t * gradientSquare (information K t) y) ≤ Real.exp (l*L+l*L) := by
    have he := Real.add_one_le_exp (l*L+l*L)
    have q := mul_le_mul_of_nonneg_left (gradient_control h ht y) hl.le
    change l * (t * gradientSquare (information K t) y) ≤ l * (2*L) at q
    linarith only [q,he]
  rw [tiltVector,ip_mul,ip_square,inv_pow,Real.sq_sqrt (by positivity)]
  simp only [scoreVec,sum_score_sq h]
  rw [← Real.exp_add,← neg_add,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [← mul_assoc] at h1
  exact le_trans (le_of_eq (mul_comm _ _)) h1

theorem tiltVector_identity (h : IsIntegerTile K) (l t : ℝ) (y : Vect n) :
    heatDensity K t y * ip (tiltVector K l t y) (scoreVec K t y) =
      tilt K l t y * gradientSquare (information K t) y := by
  rw [tiltVector,ip_smul,ip_square,← mul_assoc]
  have e : heatDensity K t y * Real.exp (-(l*information K t y)) = tilt K l t y := by
    rw [← heat_exp h t y,← Real.exp_add,tilt_eq h]
    congr 1
    ring
  simp only [e,scoreVec,sum_score_sq h]

namespace Slicing.Faces

variable {k : ℕ} {J : Set (Eucl (k+1))} (A : Faces J)

include A in
theorem weighted_gradient_bound (hl : 0 < l) (ht : 0 < t) :
    weightedGradient J l t ≤ (Real.sqrt (l*t))⁻¹ * normalizedArea J := by
  have hp : 0 < (Real.sqrt (l*t))⁻¹ := by positivity
  have he := A.flux_upper hp ht (tiltVector_cont A.tile l t) (tiltVector_size A.tile hl ht)
  rw [A.flux_formula ht (tiltVector_cont A.tile l t) hp (tiltVector_size A.tile hl ht)] at he
  simp_rw [tiltVector_identity A.tile] at he
  exact he

include A in
theorem tilt_loss_deriv (hl : 0 < l) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => 1 - mass J l u - (1+l)*normalizedArea J * Real.sqrt (l*u))
      (l/2 * (1+l) * (weightedGradient J l t -
        (Real.sqrt (l*t))⁻¹ * normalizedArea J)) t := by
  have dm := integrated_heat_equation A.tile hl ht
  rw [ibp A.tile hl ht] at dm
  have ds := ((hasDerivAt_id' t).const_mul l).sqrt (show l*t ≠ 0 by positivity)
  convert (dm.const_sub 1).sub (ds.const_mul ((1+l)*normalizedArea J)) using 1
  ring

include A in
theorem tilt_loss (hl : 0 < l) (ht : 0 < t) :
    1 - mass J l t ≤ (1+l)*normalizedArea J * Real.sqrt (l*t) := by
  let g := fun u : ℝ => 1 - mass J l u - (1+l)*normalizedArea J * Real.sqrt (l*u)
  have step (u : ℝ) (hu : 0 < u) : DifferentiableAt ℝ g u ∧ deriv g u ≤ 0 := by
    have he := A.tilt_loss_deriv hl hu
    refine ⟨he.differentiableAt,?_⟩
    unfold g
    rw [he.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (A.weighted_gradient_bound hl hu))
  have anti : AntitoneOn g (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun x hx => (step x hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (step x (interior_subset hx)).1.differentiableWithinAt
    · exact fun x hx => (step x (interior_subset hx)).2
  have h0 : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero,sub_self,sub_zero,g] using
      ((mass_zero A.tile hl).const_sub 1).sub
      (((h0.const_mul l).sqrt).const_mul ((1+l)*normalizedArea J))
  apply sub_nonpos.mp
  change g t ≤ 0
  apply ge_of_tendsto hp
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
    with u hu hu'
  exact anti hu ht (le_of_lt hu')

#print axioms tilt_loss
end Slicing.Faces

end

end IntegerLatticeTiles

end

section

/-!
The lower and upper information tails allow a bounded smooth test.
Only a loss of order the inverse square root of the upper endpoint
will remain in the dimensional limit.
-/

open Set Real MeasureTheory Filter

namespace IntegerLatticeTiles
noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {t l B δ : ℝ}

namespace Clip

variable (C : Clip)

def bulk (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) (y : Vect n) :=
  heatDensity K t y * (2 * scaledInfo K t y * C.P (scaledInfo K t y))

theorem bulk_integrable (h : IsIntegerTile K) (ht : 0 < t) :
    Integrable (C.bulk K t) := by
  have ci := scaled_continuous h t
  have cp := C.P_comp ci (scaled_nonneg h ht)
  have cb : Continuous (C.bulk K t) :=
    (continuous_heat h t).mul ((continuous_const.mul ci).mul cp)
  apply ((heat_integrable h ht).mul_const (2*C.level)).mono' cb.aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,bulk,abs_mul,abs_of_pos (heatDensity_pos h _ _),
    mul_assoc (2:ℝ),abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (C.rP_bound (scaled_nonneg h ht _)) (by norm_num))
    (heatDensity_pos h _ _).le

theorem vector_norm (h : IsIntegerTile K) (hn : 0 < n) (ht : 0 < t) (y : Vect n) :
    ip (C.vector K t y) (C.vector K t y) ≤ 1^2 := by
  simpa only [one_pow] using C.vector_unit h hn ht y

theorem tile_deviation (_h : IsIntegerTile K) (hn : 0 < n) (t : ℝ) (y : Vect n) :
    2 * C.defect (tileFlow K) K t y =
      C.bulk K t y - (Real.sqrt n)⁻¹ *
        (heatDensity K t y * ip (C.vector K t y) (scoreVec K t y)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have s2 : (∑ i, (tileFlow K).v t i y * score K t i y) =
      ∑ i, (score K t i y)^2 := by simp only [tileFlow,pow_two]
  rw [defect,deviation,s2,bulk,vector,ip_smul,ip_square]
  simp only [tileFlow,scoreVec]
  field_simp
  ring

theorem bulk_upper {k : ℕ} {J : Set (EuclideanSpace ℝ (Fin (k+1)))} (A : Slicing.Faces J)
    (ht : 0 < t) :
    2*t*deriv (C.mean (tileFlow J) J) t + (∫ y, C.bulk J t y) ≤
    A.avg (A.boundaryTest t (C.vector J t)) / Real.sqrt ((k:ℝ)+1) +
      2*C.cap/(((k:ℝ)+1)*t) := by
  have hn : 0 < k+1 := Nat.succ_pos k
  have h := A.tile
  obtain ⟨R,hr⟩ := bounded_extent h
  have cp := C.vector_continuous h ht
  have fit := A.flux_integrable ht cp zero_lt_one (C.vector_norm h hn ht)
  have hb := mul_le_mul_of_nonneg_left
    (C.defect_bound (tile_caloric h hr) h hr hn ht) (show (0:ℝ) ≤ 2 by norm_num)
  rw [← integral_const_mul] at hb
  simp_rw [C.tile_deviation h hn t] at hb
  rw [integral_sub (C.bulk_integrable h ht) (fit.const_mul _),integral_const_mul,
    ← A.flux_formula ht cp zero_lt_one (C.vector_norm h hn ht),
    inv_mul_eq_div,Nat.cast_add,Nat.cast_one,mul_add,← mul_div_assoc] at hb
  linarith only [hb]

def levelSet (K : Set (EuclideanSpace ℝ (Fin n))) (t δ : ℝ) :=
  {y | information K t y ≤ (n:ℝ)*(entropyProfile t - δ*t)}

theorem under_weight (h : IsIntegerTile K) (hn : 0 < n) (ht : 0 < t) (hB : 0 < B)
    (y : Vect n) (hy : B ≤ scaledInfo K t y) :
    2 * tilt K (1/(B*n*t)) t y ≤ heatDensity K t y := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let l := 1/(B*n*t)
  have he : 1 ≤ l * information K t y := by
    have q := (le_div_iff₀ (by positivity : 0 < (n:ℝ)*t)).mp hy
    unfold l
    rw [one_div_mul_eq_div,one_le_div (by positivity),mul_assoc]
    exact q
  have he' : 2 ≤ Real.exp (l*information K t y) := by
    linarith only [Real.add_one_le_exp (l*information K t y),he]
  exact (mul_le_mul_of_nonneg_right he' (tilt_pos h l t y).le).trans_eq
    ((mul_comm _ _).trans (exp_info h l t y))

theorem bulk_minorant (h : IsIntegerTile K) (hn : 0 < n) (ht : 0 < t)
    (hB : C.a < B) (hb : 2*B < C.b)
    (margin : (C.a+δ)*t ≤ entropyProfile t) (y : Vect n) :
    C.level*(1-2*B/C.b) *
      (heatDensity K t y - (levelSet K t δ).indicator (heatDensity K t) y -
        2 * (heatDensity K t y - tilt K (1/(B*n*t)) t y)) ≤ C.bulk K t y := by
  have hp := C.pos.trans hB
  have hp' := C.pos.trans C.lt
  have hl : 0 < 1/(B*(n:ℝ)*t) := by positivity
  have hi := heatDensity_pos h t y
  have hs := scaled_nonneg h ht y
  have hC := mul_nonneg C.level_pos.le (sub_nonneg.mpr ((div_le_one hp').mpr hb.le))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have base : 0 ≤ C.bulk K t y :=
    mul_nonneg hi.le (mul_nonneg (mul_nonneg (by norm_num) hs) (C.P_nonneg hs))
  have le := tilt_le h hl ht y
  by_cases low : y ∈ levelSet K t δ
  · rw [indicator_of_mem low]
    exact (mul_nonpos_of_nonneg_of_nonpos hC (by linarith only [le])).trans base
  rw [indicator_of_not_mem low,sub_zero]
  have h1 : C.a ≤ scaledInfo K t y := by
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)*t)).mpr
    have hv : (n:ℝ)*(entropyProfile t-δ*t) < information K t y := lt_of_not_ge low
    linarith only [hv,mul_le_mul_of_nonneg_left margin hn'.le]
  rcases le_total (scaledInfo K t y) B with h2|h2
  · apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr le))) hC)
    rw [mul_comm _ (heatDensity K t y)]
    exact mul_le_mul_of_nonneg_left (C.P_bulk h1 h2) hi.le
  · have hq := under_weight h hn ht hp y h2
    exact (mul_nonpos_of_nonneg_of_nonpos hC (by linarith only [hq])).trans base

theorem bulk_lower (h : IsIntegerTile K) (hn : 0 < n) (ht : 0 < t)
    (hδ : 0 < δ) (hB : C.a < B) (hb : 2*B < C.b)
    (margin : (C.a+δ)*t ≤ entropyProfile t) :
    C.level*(1-2*B/C.b) *
      (1 - Real.exp (-(n:ℝ) * (δ*t)^2/2) - 2*(1 - mass K (1/(B*n*t)) t)) ≤
       ∫ y, C.bulk K t y := by
  have hp := C.pos.trans hB
  have hp' := C.pos.trans C.lt
  have hl : 0 < 1/(B*(n:ℝ)*t) := by positivity
  have hC := mul_nonneg C.level_pos.le (sub_nonneg.mpr ((div_le_one hp').mpr hb.le))
  have heat := heat_integrable h ht
  have tiltI := tilt_integrable h hl ht
  have m : MeasurableSet (levelSet K t δ) :=
    measurableSet_le (continuous_info h t).measurable measurable_const
  have left := heat.sub (heat.indicator m)
  have right := (heat.sub tiltI).const_mul 2
  have he := integral_mono ((left.sub right).const_mul (C.level*(1-2*B/C.b)))
    (C.bulk_integrable h ht) (C.bulk_minorant h hn ht hB hb margin)
  have s := integral_sub left right
  simp only [Pi.sub_apply] at he s
  rw [integral_const_mul,s,
    integral_sub heat (heat.indicator m),integral_const_mul,
    integral_sub heat tiltI,integral_indicator m,heat_unit h ht] at he
  apply le_trans _ he
  exact mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub le_rfl
    (information_tail h hn ht (mul_pos hδ ht))) le_rfl) hC

#print axioms bulk_lower
#print axioms bulk_upper
end Clip

end

end IntegerLatticeTiles

end
