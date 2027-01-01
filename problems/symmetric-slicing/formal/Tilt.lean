import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A comparison of log power integrals on one ordered probability space.
The measure can have atoms. The functions may be unbounded. -/
namespace Slicing.Tilt
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def weight (g : ℝ → ℝ) (t x : ℝ) : ℝ := exp (-t*g x)
def mass (μ : Measure ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, weight g t x ∂μ
def tilted (μ : Measure ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x, f x * weight g t x ∂μ) / mass μ g t

private lemma wt_bound {g : ℝ → ℝ} (hg : 0 ≤ g) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖weight g t x‖ ≤ (1 : ℝ) := by
  rw [weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hg x)

omit [IsProbabilityMeasure μ] in
private lemma wt_meas {g : ℝ → ℝ} (hg : Measurable g) (t : ℝ) :
    AEStronglyMeasurable (weight g t) μ := by
  exact (measurable_const.mul hg).exp.aestronglyMeasurable

private lemma wt_int {g : ℝ → ℝ} (hg : 0 ≤ g) (mg : Measurable g) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (weight g t) μ :=
  (integrable_const (1 : ℝ)).mono' (wt_meas mg t) (ae_of_all μ (wt_bound hg ht))

omit [IsProbabilityMeasure μ] in
private lemma mul_int {g f : ℝ → ℝ} (hf : Integrable f μ) (hg : 0 ≤ g)
    (mg : Measurable g) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => f x * weight g t x) μ := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (wt_meas mg t))
  exact ae_of_all _ fun x => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (wt_bound hg ht x)

theorem mass_pos {g : ℝ → ℝ} (hg : 0 ≤ g) (mg : Measurable g)
    {t : ℝ} (ht : 0 ≤ t) : 0 < mass μ g t :=
  integral_exp_pos (wt_int hg mg ht)

/-- A decreasing likelihood ratio lowers the expectation of any increasing test. -/
theorem comparison {f g h : ℝ → ℝ} (hf : Integrable f μ) (mf : Monotone f)
    (hg : 0 ≤ g) (mg : Measurable g) (hh : 0 ≤ h) (mh : Measurable h)
    (inc : Monotone (fun x => h x - g x)) {t : ℝ} (ht : 0 ≤ t) :
    tilted μ f h t ≤ tilted μ f g t := by
  let a := weight g t
  let b := weight h t
  have ia : Integrable a μ := wt_int hg mg ht
  have ib : Integrable b μ := wt_int hh mh ht
  have ifa : Integrable (fun x => f x * a x) μ := mul_int hf hg mg ht
  have ifb : Integrable (fun x => f x * b x) μ := mul_int hf hh mh ht
  have ratio (x y : ℝ) (hxy : x ≤ y) : a x*b y ≤ b x*a y := by
    unfold a b weight
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (inc hxy) ht]
  have step (y : ℝ) :
      (∫ x, f x*b x ∂μ)*a y + (∫ x, a x ∂μ)*(f y*b y) ≤
      (∫ x, f x*a x ∂μ)*b y + (∫ x, b x ∂μ)*(f y*a y) := by
    rw [← integral_mul_const, ← integral_mul_const, ← integral_mul_const,
      ← integral_mul_const,
      ← integral_add (ifb.mul_const _) (ia.mul_const _),
      ← integral_add (ifa.mul_const _) (ib.mul_const _)]
    apply integral_mono ((ifb.mul_const _).add (ia.mul_const _))
      ((ifa.mul_const _).add (ib.mul_const _))
    intro x
    simp only [Pi.add_apply]
    rcases le_total x y with hxy|hyx
    · linarith only [mul_nonneg (sub_nonneg.mpr (mf hxy))
        (sub_nonneg.mpr (ratio x y hxy))]
    · linarith only [mul_nonneg (sub_nonneg.mpr (mf hyx))
        (sub_nonneg.mpr (ratio y x hyx))]
  have fin := integral_mono
    ((ia.const_mul (∫ x, f x*b x ∂μ)).add (ifb.const_mul (∫ x, a x ∂μ)))
    ((ib.const_mul (∫ x, f x*a x ∂μ)).add (ifa.const_mul (∫ x, b x ∂μ))) step
  simp only [Pi.add_apply] at fin
  rw [integral_add (ia.const_mul _) (ifb.const_mul _),
      integral_add (ib.const_mul _) (ifa.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at fin
  unfold tilted
  apply (div_le_div_iff₀ (mass_pos hh mh ht) (mass_pos hg mg ht)).mpr
  change (∫ x, f x*b x ∂μ)*(∫ x, a x ∂μ) ≤ (∫ x, f x*a x ∂μ)*(∫ x, b x ∂μ)
  linarith only [fin]

private theorem mass_cont {g : ℝ → ℝ} (hg : 0 ≤ g) (mg : Measurable g) :
    ContinuousOn (mass μ g) (Ici 0) := by
  apply continuousOn_of_dominated (F := weight g) (bound := fun _ => (1:ℝ))
  · exact fun t _ => wt_meas mg t
  · exact fun _ ht => ae_of_all μ (wt_bound hg ht)
  · exact integrable_const _
  · exact ae_of_all μ fun x => by unfold weight; fun_prop

theorem slope {g : ℝ → ℝ} (hg : 0 ≤ g) (mg : Measurable g) (ig : Integrable g μ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z => Real.log (mass μ g z)) (-tilted μ g g t) t := by
  let D := fun z x => -(g x * weight g z x)
  have hd : HasDerivAt (mass μ g) (∫ x, D t x ∂μ) t := by
    have hs : Ioi (0:ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := weight g) (F' := D) (bound := fun x => ‖g x‖)
      hs (Eventually.of_forall fun z => wt_meas mg z) (wt_int hg mg ht.le)
      (mul_int ig hg mg ht.le).neg.aestronglyMeasurable ?_ ig.norm ?_).2
    · refine ae_of_all _ fun x z hz => ?_
      unfold D
      rw [norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (wt_bound hg (le_of_lt hz) x)
    · refine ae_of_all _ fun x z _ => ?_
      refine (((hasDerivAt_id' z).neg.mul_const (g x)).exp).congr_deriv ?_
      unfold D weight
      simp only [Pi.neg_apply]
      ring
  refine (hd.log (mass_pos hg mg ht.le).ne').congr_deriv ?_
  unfold D tilted
  rw [integral_neg, neg_div]

def scaled (r : ℝ) (f : ℝ → ℝ) (x : ℝ) := r*f x
def term (μ : Measure ℝ) (f : ℝ → ℝ) (r t : ℝ) :=
  Real.log (mass μ (scaled r f) t) / r

private lemma sc_nonneg {f : ℝ → ℝ} {r : ℝ} (hf : 0 ≤ f) (hr : 0 < r) :
    0 ≤ scaled r f := fun x => mul_nonneg hr.le (hf x)

private lemma sc_meas {f : ℝ → ℝ} (hf : Monotone f) (r : ℝ) :
    Measurable (scaled r f) := measurable_const.mul hf.measurable

private lemma term_deriv {f : ℝ → ℝ} {r t : ℝ} (mf : Monotone f) (hf : 0 ≤ f)
    (integ : Integrable f μ) (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (term μ f r) (-tilted μ f (scaled r f) t) t := by
  refine ((slope (sc_nonneg hf hr) (sc_meas mf r)
      (integ.const_mul r) ht).div_const r).congr_deriv ?_
  unfold tilted
  have iden : (∫ x, scaled r f x * weight (scaled r f) t x ∂μ) =
      r * (∫ x, f x * weight (scaled r f) t x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ fun x => mul_assoc _ _ _
  rw [iden]
  have hp := mass_pos (μ := μ) (sc_nonneg hf hr) (sc_meas mf r) ht.le
  field_simp

private lemma term_cont {f : ℝ → ℝ} {r : ℝ} (mf : Monotone f) (hf : 0 ≤ f)
    (hr : 0 < r) : ContinuousOn (term μ f r) (Ici 0) := by
  have cont := mass_cont (μ := μ) (sc_nonneg hf hr) (sc_meas mf r)
  exact (cont.log (fun _ ht => (mass_pos (sc_nonneg hf hr) (sc_meas mf r) ht).ne')).div_const _

theorem term_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ) (r : ℝ) :
    term μ f r 0 = 0 := by
  simp [term, mass, weight]

/-- The integral comparison for an arbitrary probability on the real line.
The total potential h is a nonnegative linear combination of the components.
Its scaled increments dominate each scaled individual increment. -/
theorem allocate {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (h : ℝ → ℝ) (b a : ι → ℝ) (r : ℝ)
    (hf : ∀ i, 0 ≤ f i) (mf : ∀ i, Monotone (f i)) (ifn : ∀ i, Integrable (f i) μ)
    (hh : 0 ≤ h) (mh : Monotone h) (ih : Integrable h μ)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 < a i) (hr : 0 < r)
    (sum : ∀ x, h x = ∑ i, b i * f i x)
    (inc : ∀ i, Monotone (fun x => r * h x - a i * f i x)) :
    ∑ i, b i * term μ (f i) (a i) 1 ≤ term μ h r 1 := by
  let F := fun t => term μ h r t - ∑ i, b i * term μ (f i) (a i) t
  let G := fun t => -tilted μ h (scaled r h) t -
    ∑ i, b i * (-tilted μ (f i) (scaled (a i) (f i)) t)
  have df (t : ℝ) (ht : 0 < t) : HasDerivAt F (G t) t := by
    refine (term_deriv mh hh ih hr ht).sub ?_
    exact HasDerivAt.fun_sum fun i _ =>
      (term_deriv (mf i) (hf i) (ifn i) (ha i) ht).const_mul (b i)
  have lin (t : ℝ) (ht : 0 < t) :
      tilted μ h (scaled r h) t = ∑ i, b i * tilted μ (f i) (scaled r h) t := by
    let W := weight (scaled r h) t
    have step : (∫ x, h x * W x ∂μ) = ∑ i, b i * (∫ x, f i x * W x ∂μ) := by
      calc
        _ = ∫ x, ∑ i, b i * (f i x * W x) ∂μ := by
          apply integral_congr_ae
          refine ae_of_all _ fun x => ?_
          change h x * W x = ∑ i, b i * (f i x * W x)
          rw [sum x, Finset.sum_mul]
          simp only [mul_assoc]
        _ = _ := by
          rw [integral_finsetSum _ (fun i _ =>
            (mul_int (ifn i) (sc_nonneg hh hr) (sc_meas mh r) ht.le).const_mul (b i))]
          simp only [integral_const_mul, W]
    unfold tilted
    unfold W at step
    rw [step, Finset.sum_div]
    simp only [mul_div_assoc]
  have nn (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    unfold G
    rw [lin t ht, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro i _
    have z := comparison (ifn i) (mf i) (sc_nonneg (hf i) (ha i))
      (sc_meas (mf i) (a i)) (sc_nonneg hh hr) (sc_meas mh r) (inc i) ht.le
    rw [mul_neg, neg_sub_neg, sub_nonneg]
    exact mul_le_mul_of_nonneg_left z (hb i)
  have cont : ContinuousOn F (Ici 0) := by
    refine (term_cont mh hh hr).sub ?_
    exact continuousOn_finsetSum _ fun i _ =>
      (term_cont (mf i) (hf i) (ha i)).const_mul (b i)
  have mono : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) cont ?_ ?_
    · rw [interior_Ici]
      exact fun t ht => (df t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(df t ht).deriv]
      exact nn t ht
  have hzero : (0:ℝ) ∈ Ici 0 := by simp
  have hone : (1:ℝ) ∈ Ici 0 := (zero_le_one : (0:ℝ) ≤ 1)
  have result := mono hzero hone zero_le_one
  simpa [F, term_zero, sub_nonneg] using result

/-- Centered deficit defined by actual exponential and first-moment integrals. -/
def gain (μ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  (∫ x, f x ∂μ) + term μ f r 1

/-- A simultaneous comparison at positive rates, including unbounded profiles. -/
theorem gain_sum {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (h : ℝ → ℝ) (b a : ι → ℝ) (r : ℝ)
    (hf : ∀ i, 0 ≤ f i) (mf : ∀ i, Monotone (f i)) (ifn : ∀ i, Integrable (f i) μ)
    (hh : 0 ≤ h) (mh : Monotone h) (ih : Integrable h μ)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 < a i) (hr : 0 < r)
    (sum : ∀ x, h x = ∑ i, b i * f i x)
    (inc : ∀ i, Monotone (fun x => r * h x - a i * f i x)) :
    ∑ i, b i * gain μ (f i) (a i) ≤ gain μ h r := by
  have e : (∫ x, h x ∂μ) = ∑ i, b i * (∫ x, f i x ∂μ) := by
    calc
      _ = ∫ x, ∑ i, b i * f i x ∂μ := integral_congr_ae (ae_of_all μ sum)
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => (ifn i).const_mul (b i))]
        simp only [integral_const_mul]
  unfold gain
  simp only [mul_add, Finset.sum_add_distrib, e]
  exact add_le_add le_rfl (allocate f h b a r hf mf ifn hh mh ih hb ha hr sum inc)

#print axioms mass_pos
#print axioms comparison
#print axioms slope
#print axioms term_zero
#print axioms allocate
#print axioms gain_sum
end
end Slicing.Tilt
