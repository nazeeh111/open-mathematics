import FaceIntegration

section

/-!
Integration over both sides of a tile interface. Each integral uses
a finite restriction of hypersurface area times Lebesgue measure. The
change of side preserves the measure because it translates both points.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace IntegerLatticeTiles
noncomputable section
namespace Slicing

abbrev Shift (k : ℕ) := Fin (k+1) → ℤ
abbrev Pair (k : ℕ) := Vec (k+1) × Vec (k+1)
abbrev Test (k : ℕ) := Shift k → Pair k → ℝ

variable {k : ℕ} {K : Set (Eucl (k+1))} {z : Shift k}

def shiftVec (z : Shift k) := integerCoordinates (k+1) z

theorem area_translation (b : Vec (k+1)) :
    MeasurePreserving (fun x => x+b) (area k) (area k) := by
  have he : Measurable (fun x : Vec (k+1) => x+b) := measurable_id.add measurable_const
  refine ⟨he,?_⟩
  ext F hf
  let E := (coord (k+1)).symm
  have e : E '' ((fun x => x+b) ⁻¹' F) = (fun x => x-E b) '' (E '' F) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨E (x+b),⟨x+b,hx,rfl⟩,by simp only [map_add,add_sub_cancel_right]⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x-b,show x-b+b ∈ F by rwa [sub_add_cancel],map_sub _ _ _⟩
  have hi : Isometry (fun x : Eucl (k+1) => x-E b) :=
    Isometry.of_dist_eq (fun x y => by
      rw [dist_eq_norm,dist_eq_norm,show x-E b-(y-E b) = x-y by abel])
  rw [Measure.map_apply he hf,area_eq (he hf),area_eq hf,e,
    hi.hausdorffMeasure_image (Or.inl (by positivity))]

def changeSide (z : Shift k) := Homeomorph.addRight (-shiftVec z)

theorem switch_mem (z : Shift k) {x : Vec (k+1)} (hx : x ∈ face K z) :
    changeSide z x ∈ face K (-z) := by
  obtain ⟨h1,h2⟩ := hx
  rw [cell_image] at h2
  obtain ⟨y,hy,he⟩ := h2
  change x+ -shiftVec z ∈ _
  refine ⟨?_,?_⟩
  · unfold shiftVec
    rw [← he,show integerCoordinates _ z + y + -integerCoordinates _ z = y by abel]
    exact hy
  · rw [cell_image]
    refine ⟨x,h1,?_⟩
    change integerCoordinates (k+1) (-z) + x = x + -shiftVec z
    rw [map_neg]
    exact add_comm _ _

theorem switch_image (K : Set (Eucl (k+1))) (z : Shift k) :
    changeSide z '' face K z = face K (-z) := by
  refine Set.Subset.antisymm (image_subset_iff.mpr (fun _ hx => switch_mem z hx)) ?_
  intro x hx
  have h' := switch_mem _ hx
  rw [neg_neg] at h'
  refine ⟨_,h',?_⟩
  change x+ -shiftVec (-z)+ -shiftVec z = x
  simp only [shiftVec,map_neg,neg_neg]
  abel

theorem neg_neighbour (hz : z ∈ neighbours K) : -z ∈ neighbours K := by
  refine ⟨neg_ne_zero.mpr hz.1,?_⟩
  rw [← switch_image K z]
  exact hz.2.image _

def faceMeasure (K : Set (Eucl (k+1))) (z : Shift k) := (area k).restrict (face K z)
def pairMeasure (K : Set (Eucl (k+1))) (z : Shift k) : Measure (Pair k) :=
  (faceMeasure K z).prod volume

theorem finite_faceMeasure (h : IsIntegerTile K) (hz : z ≠ 0) :
    IsFiniteMeasure (faceMeasure K z) := by
  constructor
  rw [faceMeasure,Measure.restrict_apply_univ]
  exact lt_top_iff_ne_top.mpr (face_finite h hz)

theorem exchange_preserving (h : IsIntegerTile K) (hz : z ≠ 0) :
    MeasurePreserving (Prod.map (changeSide z) (changeSide z))
      (pairMeasure K z) (pairMeasure K (-z)) := by
  letI := finite_faceMeasure h hz
  have ht : MeasurePreserving (changeSide z) (area k) (area k) := area_translation _
  have he : MeasurePreserving (changeSide z) (faceMeasure K z) (faceMeasure K (-z)) := by
    have q := ht.restrict_image_emb (changeSide z).measurableEmbedding (face K z)
    rw [switch_image] at q
    exact q
  have hv : MeasurePreserving (changeSide z) volume volume :=
    measurePreserving_add_right volume _
  exact he.prod hv

def switch (f : Test k) (z : Shift k) (p : Pair k) :=
  f (-z) (changeSide z p.1,changeSide z p.2)

theorem exchange_embedding (z : Shift k) :
    MeasurableEmbedding (Prod.map (changeSide z) (changeSide z)) :=
  ((changeSide z).toMeasurableEquiv.prodCongr
    (changeSide z).toMeasurableEquiv).measurableEmbedding

namespace Faces

variable (A : Faces K) {f g : Test k}

def avg (A : Faces K) (f : Test k) := ∑ z ∈ A.indexes, ∫ p, f z p ∂pairMeasure K z
def admissible (A : Faces K) (f : Test k) :=
  ∀ z ∈ A.indexes, Integrable (f z) (pairMeasure K z)

theorem neg_index (hz : z ∈ A.indexes) : -z ∈ A.indexes :=
  (mem_shifts _).mpr (neg_neighbour ((mem_shifts _).mp hz))

theorem neg_sum (f : Shift k → ℝ) :
    (∑ z ∈ A.indexes, f (-z)) = ∑ z ∈ A.indexes, f z := by
  apply Finset.sum_bij' (fun z _ => -z) (fun z _ => -z)
  · exact fun _ _ => neg_neg _
  · exact fun _ _ => neg_neg _
  · exact fun _ _ => rfl
  · exact fun _ hz => A.neg_index hz
  · exact fun _ hz => A.neg_index hz

theorem avg_switch (f : Test k) : A.avg (switch f) = A.avg f := by
  unfold avg
  refine Eq.trans ?_ (A.neg_sum (fun z => ∫ p, f z p ∂pairMeasure K z))
  apply Finset.sum_congr rfl
  intro z hz
  exact (exchange_preserving A.tile (A.active hz)).integral_comp
    (exchange_embedding z) (f (-z))

theorem switch_ok (hf : A.admissible f) : A.admissible (switch f) := by
  intro z hz
  exact ((exchange_preserving A.tile (A.active hz)).integrable_comp_emb
    (exchange_embedding z)).mpr (hf _ (A.neg_index hz))

theorem avg_add (hf : A.admissible f) (hg : A.admissible g) :
    A.avg (f+g) = A.avg f + A.avg g := by
  rw [avg,avg,avg,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z hz => integral_add (hf z hz) (hg z hz)

theorem avg_sub (hf : A.admissible f) (hg : A.admissible g) :
    A.avg (f-g) = A.avg f - A.avg g := by
  rw [avg,avg,avg,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z hz => integral_sub (hf z hz) (hg z hz)

theorem avg_scale (r : ℝ) (f : Test k) : A.avg (r • f) = r * A.avg f := by
  simp only [avg,Pi.smul_apply,smul_eq_mul,integral_const_mul,Finset.mul_sum]

theorem add_ok (hf : A.admissible f) (hg : A.admissible g) : A.admissible (f+g) :=
  fun _ hz => (hf _ hz).add (hg _ hz)

theorem sub_ok (hf : A.admissible f) (hg : A.admissible g) : A.admissible (f-g) :=
  fun _ hz => (hf _ hz).sub (hg _ hz)

theorem scale_ok (r : ℝ) (hf : A.admissible f) : A.admissible (r • f) :=
  fun _ hz => (hf _ hz).const_mul r

theorem avg_mono (hf : A.admissible f) (hg : A.admissible g)
    (he : ∀ z ∈ A.indexes, ∀ p, f z p ≤ g z p) :
    A.avg f ≤ A.avg g :=
  Finset.sum_le_sum (fun z hz => integral_mono (hf z hz) (hg z hz) (he z hz))

#print axioms avg_switch
#print axioms avg_mono

end Faces
end Slicing

end

end IntegerLatticeTiles

end

section

/-!
Fubini estimates for interface integrals. The reference weight is the
Gaussian transition density from x to y. Its integral is exactly the
area of the tile.
-/

open Set MeasureTheory Filter
namespace IntegerLatticeTiles
noncomputable section
namespace Slicing

variable {k : ℕ} {K : Set (Eucl (k+1))} {t : ℝ} {z : Shift k}

def density (t : ℝ) : Test k := fun _ p => kernel t (p.2-p.1)

theorem kernel_slice (ht : 0 < t) (x : Vec (k+1)) :
    Integrable (fun y => kernel t (y-x)) :=
  Integrable.of_integral_ne_zero ((kernel_translate ht x).trans_ne one_ne_zero)

theorem density_positive (t : ℝ) (z : Shift k) (p : Pair k) :
    0 < density t z p := kernel_pos _ _

namespace Faces
variable (A : Faces K) {f : Test k}

theorem face_integrable (hz : z ∈ A.indexes) {f : Vec (k+1) → ℝ} (hf : Continuous f) :
    Integrable f (faceMeasure K z) := by
  letI := finite_faceMeasure A.tile (A.active hz)
  obtain ⟨B,hB⟩ := (face_compact A.tile z).exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const B).mono' hf.aestronglyMeasurable
  exact (ae_restrict_mem (face_compact A.tile z).measurableSet).mono hB

theorem density_ok (ht : 0 < t) : A.admissible (density t) := by
  intro z hz
  letI := finite_faceMeasure A.tile (A.active hz)
  have c : Continuous (density t z) := (kernel_continuous _).comp
    (continuous_snd.sub continuous_fst)
  apply (integrable_prod_iff c.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (kernel_slice ht),?_⟩
  have eq (x : Vec (k+1)) : (∫ y, ‖density t z (x,y)‖) = 1 := by
    simp_rw [Real.norm_eq_abs,abs_of_pos (density_positive t z _)]
    exact kernel_translate ht x
  simp_rw [eq]
  exact integrable_const _

theorem total_density (ht : 0 < t) :
    A.avg (density t) = normalizedArea K := by
  rw [← face_sum_real A.tile]
  apply Finset.sum_congr rfl
  intro z hz
  letI := finite_faceMeasure A.tile (A.active hz)
  have hi : Integrable (density t z) ((faceMeasure K z).prod volume) := A.density_ok ht z hz
  rw [pairMeasure,integral_prod _ hi]
  have e (x : Vec (k+1)) : (∫ y, density t z (x,y)) = 1 := kernel_translate ht x
  simp_rw [e]
  rw [faceMeasure,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem dominated_ok (ht : 0 < t) (cf : ∀ z, Continuous (f z)) {B : ℝ}
    (bound : ∀ z ∈ A.indexes, ∀ p, |f z p| ≤ B * density t z p) :
    A.admissible f := by
  intro z hz
  apply ((A.density_ok ht z hz).const_mul B).mono' (cf z).aestronglyMeasurable
  exact Eventually.of_forall fun p => (Real.norm_eq_abs _).le.trans (bound z hz p)

theorem avg_y (hf : A.admissible f) : A.avg f =
    ∫ y, ∑ z ∈ A.indexes, ∫ x, f z (x,y) ∂faceMeasure K z := by
  have h (z) (hz : z ∈ A.indexes) :
      Integrable (fun y => ∫ x, f z (x,y) ∂faceMeasure K z) := by
    letI := finite_faceMeasure A.tile (A.active hz)
    have hd : Integrable (f z) ((faceMeasure K z).prod volume) := hf z hz
    exact hd.integral_prod_right
  rw [integral_finset_sum _ h]
  apply Finset.sum_congr rfl
  intro z hz
  letI := finite_faceMeasure A.tile (A.active hz)
  exact integral_prod_symm (f z) (show Integrable (f z) ((faceMeasure K z).prod volume) from hf z hz)

theorem avg_y_integrable (hf : A.admissible f) :
    Integrable (fun y => ∑ z ∈ A.indexes, ∫ x, f z (x,y) ∂faceMeasure K z) := by
  apply integrable_finset_sum
  intro z hz
  letI := finite_faceMeasure A.tile (A.active hz)
  have hd : Integrable (f z) ((faceMeasure K z).prod volume) := hf z hz
  exact hd.integral_prod_right

theorem nonneg_avg (cf : ∀ z, Continuous (f z))
    (pos : ∀ z, ∀ p, 0 ≤ f z p) {g : Vec (k+1) → ℝ}
    (ig : Integrable g) (upper : ∀ y,
      ∑ z ∈ A.indexes, ∫ x, f z (x,y) ∂faceMeasure K z ≤ g y) :
    A.admissible f ∧ A.avg f ≤ ∫ y, g y := by
  have ok : A.admissible f := by
    intro z hz
    letI := finite_faceMeasure A.tile (A.active hz)
    have hi (y : Vec (k+1)) : Integrable (fun x => f z (x,y)) (faceMeasure K z) :=
      A.face_integrable hz ((cf z).comp (continuous_id.prodMk continuous_const))
    change Integrable _ ((faceMeasure K z).prod volume)
    apply (integrable_prod_iff' (cf z).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hi,?_⟩
    apply ig.mono' (cf z).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    have nn (w : Shift k) : 0 ≤ ∫ x, f w (x,y) ∂faceMeasure K w :=
      integral_nonneg fun x => pos _ _
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (pos z _),abs_of_nonneg (nn z)]
    exact (Finset.single_le_sum (f := fun w => ∫ x, f w (x,y) ∂faceMeasure K w)
      (fun w _ => nn w) hz).trans (upper y)
  refine ⟨ok,?_⟩
  rw [A.avg_y ok]
  exact integral_mono (A.avg_y_integrable ok) ig upper

theorem envelope_ok (cf : ∀ z, Continuous (f z)) {g : Vec (k+1) → ℝ}
    (ig : Integrable g) (upper : ∀ z ∈ A.indexes, ∀ x ∈ coordinates K,
      ∀ y, |f z (x,y)| ≤ g y) : A.admissible f := by
  intro z hz
  letI := finite_faceMeasure A.tile (A.active hz)
  have hi : Integrable (fun p : Pair k => g p.2) ((faceMeasure K z).prod volume) := by
    apply (integrable_prod_iff (ig.aestronglyMeasurable.snd (μ := faceMeasure K z))).mpr
    exact ⟨Eventually.of_forall fun _ => ig,integrable_const (∫ y, ‖g y‖)⟩
  apply hi.mono' (cf z).aestronglyMeasurable
  have h : ∀ᵐ x ∂faceMeasure K z, x ∈ face K z :=
    ae_restrict_mem (face_compact A.tile z).measurableSet
  have hx : ∀ᵐ p ∂(faceMeasure K z).prod (volume : Measure (Vec (k+1))), p.1 ∈ face K z :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h
  filter_upwards [hx] with p hp
  exact (Real.norm_eq_abs _).le.trans (upper z hz _ hp.1 _)

#print axioms total_density
#print axioms nonneg_avg

end Faces
end Slicing

end

end IntegerLatticeTiles

end
