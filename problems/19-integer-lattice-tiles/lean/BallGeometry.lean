import HeatMass
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import AreaScale
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals

section

/-!
A unit-volume ball in dimension n has squared radius at least n/(2πe).
Integrate the normal density at the fixed variance (2πe)⁻¹ over the ball.
-/

open MeasureTheory Set Filter

namespace IntegerLatticeTiles
namespace Sphere
noncomputable section

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

def baseNoise : ℝ := (2 * Real.pi * Real.exp 1)⁻¹

theorem baseNoise_pos : 0 < baseNoise := by unfold baseNoise; positivity

theorem base_amplitude : amplitude baseNoise = Real.exp (1 / 2) := by
  have e : 2 * Real.pi * baseNoise = (Real.exp 1)⁻¹ := by
    unfold baseNoise
    field_simp [Real.pi_pos.ne']
  rw [amplitude,e,Real.log_inv,Real.log_exp,neg_neg]

theorem unit_mass_bound {n : ℕ} {r : ℝ} (_hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : E n) r) = 1) :
    Real.exp ((n : ℝ) / 2 - r^2 / (2 * baseNoise)) ≤ 1 := by
  let B := Metric.closedBall (0 : E n) r
  let f := EuclideanSpace.measurableEquiv (Fin n)
  let A := f '' B
  have comp : IsCompact A := (isCompact_closedBall (0 : E n) r).image
    (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have vol : volume A = 1 := by
    have hp : MeasurePreserving f := EuclideanSpace.volume_preserving_measurableEquiv _
    have hpre : f ⁻¹' A = B := Set.preimage_image_eq _ f.injective
    have eq := hp.measure_preimage comp.measurableSet.nullMeasurableSet
    rw [hpre] at eq
    exact eq.symm.trans hv
  let c := Real.exp ((n : ℝ) / 2 - r^2 / (2 * baseNoise))
  have less (u : Fin n → ℝ) (hu : u ∈ A) : c ≤ kernel baseNoise u := by
    obtain ⟨x,hx,rfl⟩ := hu
    have bound : ‖x‖ ≤ r := by simpa [B,Metric.mem_closedBall] using hx
    have estimate : (∑ i, (f x i)^2) ≤ r^2 := by
      have normed : ‖x‖ ^ 2 = ∑ i, (f x i) ^ 2 := by
        change ‖x‖ ^ 2 = ∑ i, (x i) ^ 2
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs]
      rw [← normed]
      exact pow_le_pow_left₀ (norm_nonneg x) bound _
    unfold c
    rw [kernel,base_amplitude,gaussianKernel,← Real.exp_nat_mul,← Real.exp_add,
      Real.exp_le_exp,neg_div,mul_one_div,sub_eq_add_neg]
    exact add_le_add_left (neg_le_neg (div_le_div_of_nonneg_right estimate
      (mul_pos zero_lt_two baseNoise_pos).le)) _
  have inorm : Integrable (kernel (n := n) baseNoise) :=
    Integrable.of_integral_ne_zero ((kernel_unit n baseNoise_pos).trans_ne one_ne_zero)
  calc
    _ = ∫ _u in A, c := by rw [setIntegral_const,Measure.real,vol]; simp [c]
    _ ≤ ∫ u in A, kernel baseNoise u :=
      setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact comp)
        inorm.integrableOn comp.measurableSet less
    _ ≤ ∫ u : Fin n → ℝ, kernel baseNoise u :=
      setIntegral_le_integral inorm (Eventually.of_forall fun u => (kernel_pos _ u).le)
    _ = 1 := kernel_unit n baseNoise_pos

theorem radius_sq {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : E n) r) = 1) :
    n * baseNoise ≤ r^2 := by
  have bound := Real.exp_le_one_iff.mp (unit_mass_bound hr hv)
  have h := (le_div_iff₀ (mul_pos zero_lt_two baseNoise_pos)).mp (sub_nonpos.mp bound)
  linarith only [h]

theorem radius_ratio {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : E n) r) = 1) :
    (n : ℝ) / r ≤ Real.sqrt ((n : ℝ) / baseNoise) := by
  have nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  apply (sq_le_sq₀ (show (0 : ℝ) ≤ (n : ℝ) / r by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (div_nonneg nonneg baseNoise_pos.le), div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hr) baseNoise_pos).mpr
  rw [pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (radius_sq hr hv) nonneg

end
end Sphere
#print axioms Sphere.radius_ratio
end IntegerLatticeTiles

end

section

/-!
Parametrize a hemisphere by slopes. The perspective chart on a sphere of
radius r is r-Lipschitz, with no loss in the Lipschitz constant at the pole.
The splitting of coordinates is volume preserving for every choice of pole.
-/

open MeasureTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace IntegerLatticeTiles.Sphere
noncomputable section

variable {k : ℕ}

abbrev Rotation (k : ℕ) := E (k+1) ≃ₗᵢ[ℝ] E (k+1)

def pair (t : ℝ) (u : E k) : E (k+1) :=
  (WithLp.equiv 2 (Fin (k+1) → ℝ)).symm (Fin.cons t (fun i => u i))

@[simp] theorem pair_head (t : ℝ) (u : E k) : pair t u 0 = t := by
  change (Fin.cons t (fun i => u i) : Fin (k+1) → ℝ) 0 = t
  rw [Fin.cons_zero]

@[simp] theorem pair_tail (t : ℝ) (u : E k) (i : Fin k) : pair t u i.succ = u i := by
  change (Fin.cons t (fun j => u j) : Fin (k+1) → ℝ) i.succ = u i
  rw [Fin.cons_succ]

theorem pair_scaled (t : ℝ) (u : E k) : pair t (t • u) = t • pair 1 u := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

theorem pair_volume :
    MeasurePreserving (fun x : ℝ × E k => pair x.1 x.2) volume volume := by
  let f := EuclideanSpace.measurableEquiv (Fin k)
  let g := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have split : MeasurePreserving g :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have tail := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin k))
  have e : (fun x : ℝ × E k => pair x.1 x.2) =
      (WithLp.equiv 2 (Fin (k+1) → ℝ)).symm ∘ g ∘ Prod.map id f := by
    funext x
    simp only [Function.comp_apply,Prod.map,id_eq,g,
      MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Fin.zero_succAbove]
    rfl
  rw [e]
  exact (PiLp.volume_preserving_equiv_symm (Fin (k+1))).comp (split.comp tail)

theorem pair_norm (u : E k) : 1 ≤ ‖pair 1 u‖ := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_succ,pair_head]
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  simp only [norm_one,one_pow]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pair_dist (u v : E k) : dist (pair 1 u) (pair 1 v) = dist u v := by
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_succ]
  simp

def ray (r : ℝ) (x : E k) : E k := r • (‖x‖⁻¹ • x)

theorem ray_measurable (r : ℝ) : Measurable (ray (k := k) r) := by
  unfold ray
  fun_prop

theorem ray_fixed {r : ℝ} {x : E k} (h : ‖x‖ = r) (hr : 0 < r) : ray r x = x := by
  rw [ray,h,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

theorem ray_pos_smul (r : ℝ) (x : E k) {t : ℝ} (ht : 0 < t) :
    ray r (t • x) = ray r x := by
  rw [ray,ray,norm_smul,Real.norm_of_nonneg ht.le,smul_smul _ t,
    mul_inv_rev, mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

theorem ray_contract {x y : E k} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  let a := ‖x‖⁻¹ • x
  let b := ‖y‖⁻¹ • y
  have xpos := zero_lt_one.trans_le hx
  have ypos := zero_lt_one.trans_le hy
  have ax : ‖x‖ • a = x := by unfold a; rw [smul_smul,mul_inv_cancel₀ xpos.ne',one_smul]
  have by' : ‖y‖ • b = y := by unfold b; rw [smul_smul,mul_inv_cancel₀ ypos.ne',one_smul]
  have aa : ‖a‖ = 1 := by
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr xpos).le,inv_mul_cancel₀ xpos.ne']
  have bb : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ypos).le,inv_mul_cancel₀ ypos.ne']
  have dot : @inner ℝ _ _ x y = ‖x‖ * (‖y‖ * @inner ℝ _ _ a b) := by
    rw [← real_inner_smul_right,← real_inner_smul_left,ax,by']
  have identity : ‖x - y‖ ^ 2 =
      (‖x‖ - ‖y‖)^2 + ‖x‖ * ‖y‖ * ‖a-b‖^2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real,aa,bb,dot]
    ring
  change ‖a-b‖ ≤ ‖x-y‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [identity]
  exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

def chart (g : Rotation k) (r : ℝ) (u : E k) : E (k+1) :=
  ray r (g.symm (pair 1 u))

theorem chart_lipschitz (g : Rotation k) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal r) (chart g r) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hx : 1 ≤ ‖g.symm (pair 1 u)‖ := by rw [g.symm.norm_map]; exact pair_norm u
  have hy : 1 ≤ ‖g.symm (pair 1 v)‖ := by rw [g.symm.norm_map]; exact pair_norm v
  rw [chart,chart,ray,ray,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg hr.le,Real.coe_toNNReal _ hr.le]
  exact mul_le_mul_of_nonneg_left ((ray_contract hx hy).trans_eq
    ((dist_eq_norm _ _).symm.trans ((g.symm.isometry.dist_eq _ _).trans (pair_dist u v)))) hr.le

end
end IntegerLatticeTiles.Sphere

end

section

/-!
On an open cap the set of directions is covered by one perspective chart.
A positive height cutoff gives an inscribed family of horizontal slices.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace IntegerLatticeTiles.Sphere
noncomputable section

variable {k : ℕ} {r h : ℝ}

def cap (g : Rotation k) (h : ℝ) : Set (E (k+1)) := {x | h < g x 0}

theorem cap_open (g : Rotation k) (h : ℝ) : IsOpen (cap g h) := by
  apply isOpen_lt continuous_const
  exact (continuous_apply _).comp
    ((EuclideanSpace.equiv (Fin (k+1)) ℝ).continuous.comp g.continuous)

theorem cap_cover (hr : 0 < r) (hh : h < r) :
    Metric.sphere (0 : E (k+1)) r ⊆ ⋃ g : Rotation k, cap g h := by
  intro x hx
  let p : E (k+1) := EuclideanSpace.single 0 r
  have e : ‖x‖ = ‖p‖ := by
    rw [Metric.mem_sphere,dist_zero_right] at hx
    rw [hx,show ‖p‖ = r from by simp [p,Real.norm_of_nonneg hr.le]]
  refine mem_iUnion.mpr ⟨Submodule.reflection (ℝ ∙ (x - p))ᗮ,?_⟩
  change h < Submodule.reflection (ℝ ∙ (x - p))ᗮ x 0
  rw [Submodule.reflection_sub e]
  simpa [p] using hh

theorem cap_cover_by_chart (g : Rotation k) (hr : 0 < r) (hh : 0 < h)
    {P : Set (E (k+1))} (hc : P ⊆ cap g h) (hs : P ⊆ Metric.sphere 0 r) :
    P ⊆ chart g r '' (chart g r ⁻¹' P) := by
  intro x hx
  let t := g x 0
  let u : E k := (WithLp.equiv 2 (Fin k → ℝ)).symm
    (fun i => t⁻¹ * g x i.succ)
  have ht : 0 < t := hh.trans (hc hx)
  have split : g x = t • pair 1 u := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [t]
    · simp only [PiLp.smul_apply,pair_tail,smul_eq_mul]
      change g x j.succ = t * (t⁻¹ * g x j.succ)
      rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  have fact : x = t • g.symm (pair 1 u) := by
    rw [← map_smul,← split,g.symm_apply_apply]
  have eq : chart g r u = x := calc
    _ = ray r (t • g.symm (pair 1 u)) := (ray_pos_smul _ _ ht).symm
    _ = x := by
      rw [← fact]
      exact ray_fixed (by simpa [Metric.mem_sphere] using hs hx) hr
  exact ⟨u,by rw [mem_preimage,eq]; exact hx,eq⟩

theorem chart_bound (g : Rotation k) (hr : 0 < r) (hh : 0 < h)
    {P : Set (E (k+1))} (hc : P ⊆ cap g h) (hs : P ⊆ Metric.sphere 0 r) :
    Measure.hausdorffMeasure (k : ℝ) P ≤
      ENNReal.ofReal (r^k * areaScale k) * volume (chart g r ⁻¹' P) := by
  have bound := (chart_lipschitz g hr).hausdorffMeasure_image_le
    (show 0 ≤ (k : ℝ) by positivity) (chart g r ⁻¹' P)
  apply (measure_mono (cap_cover_by_chart g hr hh hc hs)).trans
  rw [ENNReal.rpow_natCast,hausdorff_flat,← mul_assoc] at bound
  rw [ENNReal.ofReal_mul (pow_nonneg hr.le k),ENNReal.ofReal_pow hr.le]
  exact bound

def sector (r : ℝ) (P : Set (E (k+1))) : Set (E (k+1)) :=
  Metric.closedBall (0 : E (k+1)) r ∩ ray r ⁻¹' P

theorem measurable_sector {P : Set (E (k+1))} (mp : MeasurableSet P) :
    MeasurableSet (sector r P) :=
  measurableSet_closedBall.inter (mp.preimage (ray_measurable r))

theorem sector_disjoint {P Q : Set (E (k+1))} (d : Disjoint P Q) :
    Disjoint (sector r P) (sector r Q) :=
  disjoint_left.mpr fun _ x y => disjoint_left.mp d x.2 y.2

theorem sector_slice (g : Rotation k) {t : ℝ} (ht : 0 < t) (th : t ≤ h)
    {P : Set (E (k+1))} (hc : P ⊆ cap g h) :
    t • (chart g r ⁻¹' P) ⊆ (fun u => g.symm (pair t u)) ⁻¹' (sector r P) := by
  rintro _ ⟨u,hu,rfl⟩
  change g.symm (pair t (t • u)) ∈ sector r P
  rw [pair_scaled,map_smul]
  refine ⟨?_,?_⟩
  · have side : h < g (chart g r u) 0 := hc hu
    rw [chart,ray,map_smul,map_smul,g.apply_symm_apply,PiLp.smul_apply,
      PiLp.smul_apply,pair_head,smul_eq_mul,smul_eq_mul,mul_one,← div_eq_mul_inv] at side
    have hn : 0 < ‖g.symm (pair 1 u)‖ := by
      rw [g.symm.norm_map]
      exact zero_lt_one.trans_le (pair_norm u)
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
    exact ((lt_div_iff₀ hn).mp (th.trans_lt side)).le
  · rw [mem_preimage,ray_pos_smul _ _ ht]
    exact hu

end
end IntegerLatticeTiles.Sphere

end

section

/-!
Every slice of an inscribed cone is a homothetic copy of the set of
slopes. Fubini and Haar scaling give the volume exactly for this part
of the sector. We use only the resulting lower bound.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Pointwise

namespace IntegerLatticeTiles.Sphere
noncomputable section

variable {k : ℕ} {r h : ℝ}

theorem lintegral_power (k : ℕ) (hh : 0 < h) :
    (∫⁻ t in Ioc 0 h, ENNReal.ofReal (t^k)) =
      ENNReal.ofReal (h^(k+1) / ((k:ℝ) + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ k) (Ioc 0 h) volume :=
    ((continuous_id.pow k).continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := h))).mono_set
      Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) h)] (fun t => t ^ k) :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => pow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,← intervalIntegral.integral_of_le hh.le]
  simp

theorem sector_lower (g : Rotation k) (hh : 0 < h) {P : Set (E (k+1))}
    (mp : MeasurableSet P) (hc : P ⊆ cap g h) :
    ENNReal.ofReal (h^(k+1) / ((k:ℝ) + 1)) * volume (chart g r ⁻¹' P)
      ≤ volume (sector r P) := by
  let F : ℝ × E k → E (k+1) := fun x => g.symm (pair x.1 x.2)
  have hp : MeasurePreserving F ((volume : Measure ℝ).prod volume) volume :=
    g.symm.measurePreserving.comp pair_volume
  have ms : MeasurableSet (sector r P) := measurable_sector mp
  let slices : ℝ → ℝ≥0∞ := fun t => volume (Prod.mk t ⁻¹' (F ⁻¹' sector r P))
  let slopes := chart g r ⁻¹' P
  have aux (t : ℝ) (ht : t ∈ Ioc 0 h) :
      ENNReal.ofReal (t^k) * volume slopes ≤ slices t := by
    have lo : volume (t • slopes) ≤ slices t :=
      measure_mono (sector_slice g ht.1 ht.2 hc)
    simpa only [Measure.addHaar_smul_of_nonneg volume ht.1.le,
      E,finrank_euclideanSpace,Fintype.card_fin] using lo
  calc
    _ = (∫⁻ t in Ioc 0 h, ENNReal.ofReal (t^k) * volume slopes) := by
      rw [lintegral_mul_const _ (by fun_prop),lintegral_power k hh]
    _ ≤ ∫⁻ t in Ioc 0 h, slices t := setLIntegral_mono' measurableSet_Ioc aux
    _ ≤ ∫⁻ t, slices t := setLIntegral_le_lintegral _ _
    _ = volume (sector r P) := by
      rw [← hp.measure_preimage ms.nullMeasurableSet,Measure.prod_apply (ms.preimage hp.measurable)]

def Good (k : ℕ) (r h : ℝ) (U : Set (E (k+1))) : Prop :=
  ∀ P : Set (E (k+1)), MeasurableSet P → P ⊆ U → P ⊆ Metric.sphere 0 r →
    ENNReal.ofReal (h^(k+1) / ((k:ℝ) + 1)) * Measure.hausdorffMeasure (k : ℝ) P ≤
      ENNReal.ofReal (r^k * areaScale k) * volume (sector r P)

theorem cap_good (g : Rotation k) (hr : 0 < r) (hh : 0 < h) :
    Good k r h (cap g h) := by
  intro P mp hp hs
  let a := ENNReal.ofReal (h^(k+1) / ((k:ℝ) + 1))
  let b := ENNReal.ofReal (r^k * areaScale k)
  calc
    _ ≤ a * (b * volume (chart g r ⁻¹' P)) :=
      mul_le_mul_left' (chart_bound g hr hh hp hs) a
    _ = b * (a * volume (chart g r ⁻¹' P)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_left' (sector_lower g hh mp hp) b

theorem Good.union {U V : Set (E (k+1))} (hU : Good k r h U)
    (hV : Good k r h V) (mU : MeasurableSet U) : Good k r h (U ∪ V) := by
  intro P mp hp hs
  have mA := mp.inter mU
  have mB := mp.diff mU
  have sub : P \ U ⊆ V := fun x hx => (hp hx.1).resolve_left hx.2
  have hA := hU (P ∩ U) mA inter_subset_right (inter_subset_left.trans hs)
  have hB := hV (P \ U) mB sub (diff_subset.trans hs)
  have un : P ∩ U ∪ (P \ U) = P := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  have ds : Disjoint (P ∩ U) (P \ U) :=
    disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have us : sector r (P ∩ U) ∪ sector r (P \ U) = sector r P := by
    simp only [sector,← inter_union_distrib_left,← preimage_union,un]
  have add := add_le_add hA hB
  rwa [← mul_add,← mul_add,← measure_union ds mB,un,
    ← measure_union (sector_disjoint ds) (measurable_sector mB),us] at add

theorem good_sphere (hr : 0 < r) (hh : 0 < h) (lt : h < r) :
    Good k r h (Metric.sphere 0 r) := by
  obtain ⟨t,covers⟩ :=
    (isCompact_sphere (0 : E (k+1)) r).elim_finite_subcover
      (fun g : Rotation k => cap g h) (fun g => cap_open g h) (cap_cover hr lt)
  have cover_good (s : Finset (Rotation k)) : Good k r h (⋃ g ∈ s, cap g h) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro P _ hp _
      have empty : P = ∅ := subset_empty_iff.mp (by simpa using hp)
      simp [empty]
    | @insert g s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (cap_good g hr hh).union ih (cap_open _ _).measurableSet
  exact fun P mp hp hs => cover_good t P mp (hp.trans covers) hs

end
end IntegerLatticeTiles.Sphere

end

section

/-!
The surface area of a radius-r ball of unit volume in dimension k+1 is
at most (k+1)/r after the common Hausdorff normalization. Together with
the Gaussian radius bound this gives the needed finite-dimensional
upper bound. No isoperimetric or asymptotic theorem is used here.
-/

open MeasureTheory Set
open scoped ENNReal

namespace IntegerLatticeTiles
namespace Sphere

variable {k : ℕ} {r : ℝ}

theorem area_comparison (hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : E (k+1)) r) = 1)
    {h : ℝ} (hh : 0 < h) (lt : h < r) :
    h^(k+1) / ((k:ℝ) + 1) * surfaceArea (Metric.closedBall (0 : E (k+1)) r) ≤
      r^k * areaScale k := by
  let B := Metric.closedBall (0 : E (k+1)) r
  let P := frontier B
  have sub : P ⊆ Metric.sphere 0 r := Metric.frontier_closedBall_subset_sphere
  have bound := good_sphere hr hh lt P isClosed_frontier.measurableSet sub sub
  have thin : volume (sector r P) ≤ 1 :=
    (measure_mono (inter_subset_left : sector r P ⊆ B)).trans_eq hv
  have finite := bound.trans ((mul_le_mul_left' thin _).trans_eq (mul_one _))
  have real := ENNReal.toReal_mono ENNReal.ofReal_ne_top finite
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr.le _) (areaScale_pos k).le)] at real
  simpa only [surfaceArea,Nat.succ_sub_one,P,B] using real

theorem area_endpoint (hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : E (k+1)) r) = 1) :
    r^(k+1) / ((k:ℝ) + 1) * surfaceArea (Metric.closedBall (0 : E (k+1)) r) ≤
      r^k * areaScale k := by
  let f : ℝ → ℝ := fun h =>
    h^(k+1) / ((k:ℝ) + 1) * surfaceArea (Metric.closedBall (0 : E (k+1)) r)
  have hf : Continuous f := by unfold f; fun_prop
  have closed : IsClosed {h | f h ≤ r^k * areaScale k} := isClosed_le hf continuous_const
  have cover : Ioo 0 r ⊆ {h | f h ≤ r^k * areaScale k} := fun _ hx =>
    area_comparison hr hv hx.1 hx.2
  have contains := closure_minimal cover closed
  rw [closure_Ioo hr.ne] at contains
  exact contains (right_mem_Icc.mpr hr.le)

theorem normalized_radius (hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : E (k+1)) r) = 1) :
    normalizedArea (Metric.closedBall (0 : E (k+1)) r) ≤ ((k : ℝ) + 1) / r := by
  have core := area_endpoint hr hv
  rw [div_mul_eq_mul_div,pow_succ,mul_assoc] at core
  have prod := (div_le_iff₀ (show (0:ℝ) < k+1 by positivity)).mp core
  rw [mul_assoc] at prod
  have small := (mul_le_mul_left (pow_pos hr k)).mp prod
  rw [normalizedArea,Nat.succ_sub_one]
  apply (div_le_div_iff₀ (areaScale_pos _) hr).mpr
  rw [mul_comm,mul_comm ((k:ℝ)+1)]
  exact small

end Sphere

theorem normalizedArea_ball_le {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) r) = 1) :
    normalizedArea (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) r)
      ≤ Real.sqrt (((k : ℝ) + 1) / (2 * Real.pi * Real.exp 1)⁻¹) := by
  apply (Sphere.normalized_radius hr hv).trans
  simpa only [Sphere.baseNoise,Nat.cast_add,Nat.cast_one] using Sphere.radius_ratio hr hv

#print axioms Sphere.normalized_radius
#print axioms normalizedArea_ball_le
end IntegerLatticeTiles

end

section

/-!
The Hausdorff measure defining the denominator of the surface ratio is
finite and positive. Orthogonal projection of the entire sphere covers a
disk. This includes the zero-dimensional disk when the ball is a segment.
-/

open Set MeasureTheory
open scoped ENNReal NNReal

namespace IntegerLatticeTiles
namespace Sphere
noncomputable section

variable {k : ℕ} {r : ℝ}

def dropHead (x : E (k+1)) : E k :=
  (WithLp.equiv 2 (Fin k → ℝ)).symm fun i => x i.succ

theorem drop_lipschitz : LipschitzWith 1 (dropHead (k := k)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,
    Fin.sum_univ_succ]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem pair_sq (t : ℝ) (u : E k) : ‖pair t u‖^2 = t^2 + ‖u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
  simp [Real.norm_eq_abs]

theorem covers_disk (hr : 0 < r) :
    Metric.ball (0 : E k) r ⊆ dropHead '' frontier (Metric.closedBall 0 r) := by
  rw [frontier_closedBall _ hr.ne']
  intro u hu
  have h : ‖u‖ < r := by simpa [Metric.mem_ball] using hu
  have nn := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg u) h.le 2)
  refine ⟨pair (Real.sqrt (r^2-‖u‖^2)) u,?_,?_⟩
  · rw [Metric.mem_sphere,dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [pair_sq,Real.sq_sqrt nn,sub_add_cancel]
  · ext i
    exact pair_tail (Real.sqrt (r^2-‖u‖^2)) u i

theorem boundary_positive (hr : 0 < r) :
    0 < Measure.hausdorffMeasure (k : ℝ) (frontier (Metric.closedBall (0 : E (k+1)) r)) := by
  let U := Metric.ball (0 : E k) r
  have vp : 0 < volume U :=
    Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self hr⟩
  have bound := drop_lipschitz.hausdorffMeasure_image_le (show 0 ≤ (k : ℝ) by positivity)
    (frontier (Metric.closedBall (0 : E (k+1)) r))
  rw [ENNReal.coe_one,ENNReal.rpow_natCast,one_pow,one_mul] at bound
  refine lt_of_lt_of_le ?_ ((measure_mono (covers_disk (k := k) hr)).trans bound)
  rw [hausdorff_flat]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (areaScale_pos _)).ne' vp.ne'

theorem boundary_finite (hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : E (k+1)) r) = 1) :
    Measure.hausdorffMeasure (k : ℝ) (frontier (Metric.closedBall (0 : E (k+1)) r)) ≠ ⊤ := by
  let B := Metric.closedBall (0 : E (k+1)) r
  let P := frontier B
  have sub : P ⊆ Metric.sphere 0 r := Metric.frontier_closedBall_subset_sphere
  have bound := good_sphere hr (half_pos hr) (half_lt_self hr) P
    isClosed_frontier.measurableSet sub sub
  have thin : volume (sector r P) ≤ 1 :=
    (measure_mono (inter_subset_left : sector r P ⊆ B)).trans_eq hv
  have finite := bound.trans ((mul_le_mul_left' thin _).trans_eq (mul_one _))
  have pos : 0 < ENNReal.ofReal ((r/2)^(k+1) / ((k:ℝ)+1)) := by positivity
  intro top
  change Measure.hausdorffMeasure (k : ℝ) P = ⊤ at top
  rw [top,ENNReal.mul_top pos.ne'] at finite
  exact ENNReal.ofReal_ne_top (top_unique finite)

end
end Sphere

theorem surfaceArea_ball_pos {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) r) = 1) :
    0 < surfaceArea (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) r) := by
  rw [surfaceArea,Nat.succ_sub_one]
  exact ENNReal.toReal_pos (Sphere.boundary_positive hr).ne' (Sphere.boundary_finite hr hv)

theorem normalizedArea_ball_pos {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hv : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) r) = 1) :
    0 < normalizedArea (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) r) :=
  div_pos (surfaceArea_ball_pos hr hv) (areaScale_pos _)

#print axioms normalizedArea_ball_pos
end IntegerLatticeTiles

end
