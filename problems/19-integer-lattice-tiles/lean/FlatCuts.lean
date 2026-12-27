import Prism
import TileInterfaces
import AreaScale
import ObliquePrism
import Mathlib.Analysis.InnerProductSpace.Projection

section

/-!
Almost every line parallel to a given coordinate meets the interior
of every tile that it hits. Consequently no triple junction contributes
to any coordinate projection. This argument also covers tilings with
several neighbours on a single supporting plane.
-/

open Set MeasureTheory Filter

namespace IntegerLatticeTiles

noncomputable section

namespace Slicing

variable {k : ℕ} {K : Set (EuclideanSpace ℝ (Fin (k+1)))}

def good (K : Set (EuclideanSpace ℝ (Fin (k+1)))) (i : Fin (k+1)) (p : Vec k) :=
  ∀ z, p ∈ drop i '' cell K z → p ∈ drop i '' interior (cell K z)

def dropLinear (i : Fin (k+1)) : Vec (k+1) →ₗ[ℝ] Vec k where
  toFun := drop i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem good_ae (h : IsIntegerTile K) (i : Fin (k+1)) :
    ∀ᵐ p ∂volume, good K i p := by
  unfold good
  rw [ae_all_iff]
  intro z
  have hc : Convex ℝ (drop i '' interior (cell K z)) :=
    (cell_convex h z).interior.linear_image (dropLinear i)
  have he : drop i '' cell K z ⊆ closure (drop i '' interior (cell K z)) := by
    nth_rw 1 [← cell_closure h z]
    exact image_closure_subset_closure_image (drop_continuous i)
  have hp : ∀ᵐ p ∂volume, p ∉ frontier (drop i '' interior (cell K z)) :=
    ae_iff.mpr (by simpa using hc.addHaar_frontier volume)
  filter_upwards [hp] with p hno
  intro hx
  by_contra hn
  exact hno ⟨he hx,fun hi => hn (interior_subset hi)⟩

theorem line_witness (_h : IsIntegerTile K) {i : Fin (k+1)} {x : Vec (k+1)}
    (hg : good K i (drop i x)) {z : Fin (k+1) → ℤ} (hz : x ∈ cell K z) :
    ∃ s : ℝ, x + s • axis i ∈ interior (cell K z) := by
  obtain ⟨y,hy,e⟩ := hg z (mem_image_of_mem _ hz)
  exact ⟨y i - x i,by rw [← eq_add_axis i e.symm]; exact hy⟩

private theorem nested {i : Fin (k+1)} {x : Vec (k+1)}
    {S : Set (Vec (k+1))} (hs : Convex ℝ S) (hx : x ∈ S)
    {s t : ℝ} (ht : x + t • axis i ∈ interior S)
    (he : (0 < s ∧ s ≤ t) ∨ (t ≤ s ∧ s < 0)) :
    x + s • axis i ∈ interior S := by
  have ht0 : t ≠ 0 := by rcases he with h | h <;> linarith
  have hq : s/t ∈ Ioc (0:ℝ) 1 := by
    rcases he with ⟨hs,hst⟩ | ⟨hst,hs⟩
    · exact ⟨div_pos hs (hs.trans_le hst),(div_le_one (hs.trans_le hst)).mpr hst⟩
    · exact ⟨div_pos_of_neg_of_neg hs (hst.trans_lt hs),
        (div_le_iff_of_neg (hst.trans_lt hs)).mpr (by linarith)⟩
  have hp := hs.add_smul_mem_interior hx ht hq
  rwa [smul_smul,div_mul_cancel₀ _ ht0] at hp

theorem opposite (h : IsIntegerTile K) {i : Fin (k+1)} {x : Vec (k+1)}
    {z w : Fin (k+1) → ℤ} (hne : z ≠ w)
    (hz : x ∈ cell K z) (hw : x ∈ cell K w)
    {s t : ℝ} (hs : x+s • axis i ∈ interior (cell K z))
    (ht : x+t • axis i ∈ interior (cell K w)) :
    (0 < s ∧ t < 0) ∨ (0 < t ∧ s < 0) := by
  have disj : Disjoint (interior (cell K z)) (interior (cell K w)) :=
    translated_interiors_disjoint h hne
  have a : ¬ ((0 < s ∧ s ≤ t) ∨ (t ≤ s ∧ s < 0)) :=
    fun e => Set.disjoint_left.mp disj hs (nested (cell_convex h w) hw ht e)
  have b : ¬ ((0 < t ∧ t ≤ s) ∨ (s ≤ t ∧ t < 0)) :=
    fun e => Set.disjoint_left.mp disj (nested (cell_convex h z) hz hs e) ht
  rcases lt_trichotomy 0 s with pp|zz|nn
  · rcases lt_or_ge t 0 with lt|ge
    · exact .inl ⟨pp,lt⟩
    · rcases le_or_gt s t with st|ts
      · exact False.elim (a (.inl ⟨pp,st⟩))
      · rcases eq_or_lt_of_le ge with e|p
        · subst t
          rw [zero_smul,add_zero] at ht
          have hq : x ∈ closure (interior (cell K z)) := by rw [cell_closure h]; exact hz
          obtain ⟨u,hu,hv⟩ := mem_closure_iff.mp hq _ isOpen_interior ht
          exact False.elim (Set.disjoint_left.mp disj hv hu)
        · exact False.elim (b (.inl ⟨p,ts.le⟩))
  · subst s
    rw [zero_smul,add_zero] at hs
    have hq : x ∈ closure (interior (cell K w)) := by rw [cell_closure h]; exact hw
    obtain ⟨u,hu,hv⟩ := mem_closure_iff.mp hq _ isOpen_interior hs
    exact False.elim (Set.disjoint_left.mp disj hu hv)
  · rcases lt_trichotomy t 0 with lt|e|pos
    · rcases le_total t s with ts|st
      · exact False.elim (a (.inr ⟨ts,nn⟩))
      · exact False.elim (b (.inr ⟨st,lt⟩))
    · subst t
      rw [zero_smul,add_zero] at ht
      have hq : x ∈ closure (interior (cell K z)) := by rw [cell_closure h]; exact hz
      obtain ⟨u,hu,hv⟩ := mem_closure_iff.mp hq _ isOpen_interior ht
      exact False.elim (Set.disjoint_left.mp disj hv hu)
    · exact .inr ⟨pos,nn⟩

theorem unique_neighbour (h : IsIntegerTile K) {i : Fin (k+1)} {x : Vec (k+1)}
    (hg : good K i (drop i x)) {z w : Fin (k+1) → ℤ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hx : x ∈ face K z) (hy : x ∈ face K w) : z = w := by
  by_contra hne
  have h0 : x ∈ cell K 0 := by rw [cell_zero]; exact hx.1
  obtain ⟨s,hs⟩ := line_witness h hg h0
  obtain ⟨t,ht⟩ := line_witness h hg hx.2
  obtain ⟨u,hu⟩ := line_witness h hg hy.2
  have h1 := opposite h hz hx.2 h0 ht hs
  have h2 := opposite h hw hy.2 h0 hu hs
  have h3 := opposite h hne hx.2 hy.2 ht hu
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;> linarith

#print axioms unique_neighbour

end Slicing

end

end IntegerLatticeTiles

end

section

/-!
Normalization on flat pieces. The product coordinates used in the
integrals carry the Euclidean metric for area comparisons via the
canonical isometry from a Euclidean coordinate hyperplane.
-/

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace IntegerLatticeTiles

noncomputable section

namespace Slicing

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev coord (n : ℕ) := EuclideanSpace.equiv (Fin n) ℝ

variable {k n : ℕ}

def area (k : ℕ) : Measure (Vec (k+1)) :=
  (ENNReal.ofReal (areaScale k))⁻¹ • Measure.map (coord (k+1))
    (Measure.hausdorffMeasure (k:ℝ))

theorem area_eq {F : Set (Vec (k+1))} (hf : MeasurableSet F) :
    area k F = (ENNReal.ofReal (areaScale k))⁻¹ *
      Measure.hausdorffMeasure (k:ℝ) ((coord (k+1)).symm '' F) := by
  have e : (coord (k+1)) ⁻¹' F = (coord (k+1)).symm '' F := by
    ext x
    exact ⟨fun h => ⟨_,h,(coord (k+1)).symm_apply_apply x⟩,
      by rintro ⟨u,hu,rfl⟩; simpa using hu⟩
  rw [area,Measure.smul_apply,Measure.map_apply (coord _).continuous.measurable hf,e]
  rfl

theorem boundary_area (K : Set (Eucl (k+1))) :
    (area k (frontier (coordinates K))).toReal = normalizedArea K := by
  have e : (coord (k+1)).symm '' frontier (coordinates K) = frontier K := by
    let f := (coord (k+1)).toHomeomorph
    change f.symm '' frontier (f '' K) = frontier K
    rw [← f.image_frontier]
    exact f.toEquiv.symm_image_image _
  rw [area_eq isClosed_frontier.measurableSet,e,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (areaScale_pos _).le,normalizedArea,surfaceArea,Nat.add_sub_cancel,
    div_eq_inv_mul]

theorem horizontal_isometry (i : Fin (k+1)) (d : ℝ) :
    Isometry (fun p : Eucl k => (coord (k+1)).symm (along i (coord k p) d)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  change Real.sqrt (∑ j, dist (along i (coord k x) d j) (along i (coord k y) d j)^2) = _
  rw [i.sum_univ_succAbove]
  simp only [along_at,dist_self,zero_pow (by decide : 2 ≠ 0),zero_add,along_off]
  rfl

theorem horizontal_area (i : Fin (k+1)) {F : Set (Vec (k+1))} (hf : IsCompact F)
    {d : ℝ} (flat : ∀ x ∈ F, x i = d) :
    area k F = volume (drop i '' F) := by
  let S := (coord k) ⁻¹' (drop i '' F)
  have e : (coord (k+1)).symm '' F =
      (fun p : Eucl k => (coord (k+1)).symm (along i (coord k p) d)) '' S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      let p := (coord k).symm (drop i x)
      have he : coord k p = drop i x := (coord _).apply_symm_apply _
      refine ⟨p,show coord k p ∈ drop i '' F by rw [he]; exact mem_image_of_mem _ hx,?_⟩
      dsimp only
      rw [he,← flat x hx,rebuild]
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨x,hx,he⟩ := (show coord k p ∈ drop i '' F from hp)
      dsimp only
      rw [← he,← flat x hx,rebuild]
      exact mem_image_of_mem _ hx
  have mp : MeasurePreserving (coord k) := EuclideanSpace.volume_preserving_measurableEquiv _
  have hv : volume S = volume (drop i '' F) :=
    mp.measure_preimage (hf.image (drop_continuous i)).measurableSet.nullMeasurableSet
  rw [area_eq hf.measurableSet,e,hausdorff_isometric (horizontal_isometry i d),hv,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr (areaScale_pos _))
      ENNReal.ofReal_ne_top]

#print axioms horizontal_area
end Slicing

end

end IntegerLatticeTiles

end

section

/-!
Rotation of a flat piece into a coordinate hyperplane and the cosine
rule for the volume of its projection. All areas use the dimension's
common Hausdorff normalization.
-/

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace IntegerLatticeTiles

noncomputable section

namespace Slicing

variable {k n : ℕ}

abbrev Turn (n : ℕ) := Eucl n ≃ₗᵢ[ℝ] Eucl n

def rotate (U : Turn n) : Vec n ≃L[ℝ] Vec n :=
  ((coord n).symm.trans U.toContinuousLinearEquiv).trans (coord n)

theorem rotate_preserves (U : Turn n) : MeasurePreserving (rotate U) := by
  have h := EuclideanSpace.volume_preserving_measurableEquiv (Fin n)
  exact h.comp (U.measurePreserving.comp h.symm)

theorem rotated_volume (U : Turn n) {F : Set (Vec n)} (hf : IsCompact F) :
    volume (rotate U '' F) = volume F := by
  have h := (rotate_preserves U).measure_preimage
    (hf.image (rotate U).continuous).measurableSet.nullMeasurableSet
  rw [preimage_image_eq _ (rotate U).injective] at h
  exact h.symm

theorem rotated_area (U : Turn (k+1)) {F : Set (Vec (k+1))} (hf : IsCompact F) :
    area k (rotate U '' F) = area k F := by
  have e : (coord (k+1)).symm '' (rotate U '' F) =
      U '' ((coord (k+1)).symm '' F) := by
    rw [image_image,image_image]
    rfl
  rw [area_eq (hf.image (rotate U).continuous).measurableSet,area_eq hf.measurableSet,
      e,U.isometry.hausdorffMeasure_image (Or.inl (by positivity))]

theorem rotated_prism (U : Turn (k+1)) (F : Set (Vec (k+1))) (v : Vec (k+1)) :
    rotate U '' prism F v = prism (rotate U '' F) (rotate U v) := by
  ext x
  constructor
  · rintro ⟨y,⟨p,hp,t,ht,rfl⟩,rfl⟩
    exact ⟨_,mem_image_of_mem _ hp,t,ht,by rw [map_add,map_smul]⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,t,ht,rfl⟩
    exact ⟨p+t • v,⟨p,hp,t,ht,rfl⟩,by rw [map_add,map_smul]⟩

def linearForm (u : Eucl n) (x : Vec n) := ⟪u,(coord n).symm x⟫

theorem form_axis (u : Eucl (k+1)) (i : Fin (k+1)) :
    linearForm u (axis i) = u i := by
  change ⟪u,EuclideanSpace.single i (1:ℝ)⟫ = _
  rw [EuclideanSpace.inner_single_right]
  simp

theorem normal_frame {u : Eucl (k+1)} (hu : ‖u‖ = 1) :
    ∃ U : Turn (k+1), ∀ x, rotate U x 0 = linearForm u x := by
  let v := EuclideanSpace.single (0 : Fin (k+1)) (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  let U : Turn (k+1) := (ℝ ∙ (u-v))ᗮ.reflection
  have he : U u = v := Submodule.reflection_sub (hu.trans hv.symm)
  refine ⟨U,fun x => ?_⟩
  rw [linearForm,← U.inner_map_map,he]
  simp only [v,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

theorem flat_finite {u : Eucl (k+1)} (hu : ‖u‖ = 1)
    {F : Set (Vec (k+1))} (hf : IsCompact F) {d : ℝ} (flat : ∀ x ∈ F, linearForm u x = d) :
    area k F ≠ ∞ := by
  obtain ⟨U,he⟩ := normal_frame hu
  have eq : ∀ x ∈ rotate U '' F, x 0 = d := by
    rintro _ ⟨x,hx,rfl⟩
    rw [he,flat x hx]
  have hc := hf.image (rotate U).continuous
  rw [← rotated_area U hf,horizontal_area 0 hc eq]
  exact (hc.image (drop_continuous _)).measure_lt_top.ne

theorem drop_injective {u : Eucl (k+1)} {i : Fin (k+1)} (hi : u i ≠ 0)
    {F : Set (Vec (k+1))} {d : ℝ} (flat : ∀ x ∈ F, linearForm u x = d) :
    InjOn (drop i) F := by
  intro x hx y hy e
  have h := flat y hy
  have h' := flat x hx
  rw [eq_add_axis i e,linearForm,map_add,map_smul,inner_add_right,
    real_inner_smul_right] at h
  change linearForm u x + (y i - x i) * linearForm u (axis i) = d at h
  rw [h',form_axis] at h
  have q : (y i - x i) * u i = 0 := by linarith
  have he := sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right hi)
  exact recover i he.symm e

theorem projection_area {u : Eucl (k+1)} (hu : ‖u‖ = 1)
    {F : Set (Vec (k+1))} (hf : IsCompact F) {d : ℝ} (flat : ∀ x ∈ F, linearForm u x = d)
    {i : Fin (k+1)} (hi : u i ≠ 0) :
    volume (drop i '' F) = ENNReal.ofReal |u i| * area k F := by
  obtain ⟨U,he⟩ := normal_frame hu
  have eq : ∀ x ∈ rotate U '' F, x 0 = d := by
    rintro _ ⟨x,hx,rfl⟩
    rw [he,flat x hx]
  have hc := hf.image (rotate U).continuous
  have e : rotate U (axis i) 0 = u i := (he _).trans (form_axis _ _)
  have hn : rotate U (axis i) 0 ≠ 0 := e.trans_ne hi
  rw [← straight_volume i hf (drop_injective hi flat),
    ← rotated_volume U (compact_prism hf _),rotated_prism,oblique_volume 0 hc eq hn,
    ← horizontal_area 0 hc eq,rotated_area U hf,e]

#print axioms flat_finite
#print axioms projection_area

end Slicing

end

end IntegerLatticeTiles

end

section

/-!
A consistent choice of unit normals, including when the same supporting
hyperplane contains several neighbouring tiles. Opposite translates
use opposite normals.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace IntegerLatticeTiles
noncomputable section
namespace Slicing

variable {k n : ℕ} {K : Set (Eucl (k+1))} {z : Fin (k+1) → ℤ}

theorem form_add (u : Eucl n) (x y : Vec n) :
    linearForm u (x+y) = linearForm u x + linearForm u y := by
  simp only [linearForm,map_add,inner_add_right]

theorem form_neg (u : Eucl n) (x : Vec n) :
    linearForm (-u) x = -linearForm u x := by
  simp only [linearForm,inner_neg_left]

theorem form_smul (u : Eucl n) (s : ℝ) (x : Vec n) :
    linearForm u (s • x) = s * linearForm u x := by
  simp only [linearForm,map_smul,real_inner_smul_right]

theorem form_sum (u : Eucl (k+1)) (x : Vec (k+1)) :
    linearForm u x = ∑ i, x i * u i := by
  have e : (∑ i, x i • axis i) = x := by
    funext i
    simp [Finset.sum_apply,axis,Pi.single_apply]
  calc
    _ = linearForm u (∑ i, x i • axis i) := by rw [e]
    _ = ∑ i, linearForm u (x i • axis i) := by
      simp only [linearForm,map_sum,inner_sum]
    _ = _ := by simp only [form_smul,form_axis]

def Supports (K : Set (Eucl (k+1))) (z : Fin (k+1) → ℤ) (u : Eucl (k+1)) :=
  ‖u‖ = 1 ∧ ∃ d : ℝ, (∀ x ∈ coordinates K, linearForm u x ≤ d) ∧
    ∀ x ∈ cell K z, d ≤ linearForm u x

theorem has_support (h : IsIntegerTile K) (hz : z ≠ 0) :
    ∃ u, Supports K z u := by
  obtain ⟨f,c,hf,hu,hv⟩ := cells_separated h hz.symm
  rw [cell_zero] at hu
  let u := (coord (k+1)).symm (fun i => f (axis i))
  have e (x : Vec (k+1)) : linearForm u x = f x := by
    rw [form_sum]
    have he : (∑ i, x i • axis i) = x := by
      funext i
      simp [Finset.sum_apply,axis,Pi.single_apply]
    have hs := congrArg f he
    simp only [map_sum,map_smul,smul_eq_mul] at hs
    exact hs
  have hn : u ≠ 0 := by
    intro he
    apply hf
    ext x
    rw [← e,he,linearForm,inner_zero_left]
    rfl
  have hp := norm_pos_iff.mpr hn
  have hl (x : Vec (k+1)) :
      linearForm (‖u‖⁻¹ • u) x = ‖u‖⁻¹ * f x := by
    rw [← e,linearForm,real_inner_smul_left]
    rfl
  refine ⟨‖u‖⁻¹ • u,?_,‖u‖⁻¹*c,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  · intro x hx
    rw [hl]
    exact mul_le_mul_of_nonneg_left (hu _ hx) (by positivity)
  · intro x hx
    rw [hl]
    exact mul_le_mul_of_nonneg_left (hv _ hx) (by positivity)

theorem Supports.opposite {u : Eucl (k+1)} (hu : Supports K z u) :
    Supports K (-z) (-u) := by
  obtain ⟨hn,d,h1,h2⟩ := hu
  refine ⟨(norm_neg _).trans hn,linearForm u (integerCoordinates _ z)-d,?_,?_⟩
  · intro x hx
    have hi := h2 _ (show integerCoordinates _ z + x ∈ cell K z from ⟨x,hx,rfl⟩)
    rw [form_add] at hi
    rw [form_neg]
    linarith only [hi]
  · intro x hx
    rw [cell_image] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [form_neg,form_add,map_neg]
    have e : linearForm u (-(integerCoordinates _ z)) =
        -linearForm u (integerCoordinates _ z) := by
      simp only [linearForm,map_neg,inner_neg_right]
    rw [e]
    linarith only [h1 y hy]

theorem support_family (h : IsIntegerTile K) :
    ∃ N : (Fin (k+1) → ℤ) → Eucl (k+1),
      ∀ z ≠ 0, Supports K z (N z) ∧ N (-z) = -N z := by
  classical
  obtain ⟨index,hi⟩ := exists_injective_nat (Fin (k+1) → ℤ)
  let U := fun z : Fin (k+1) → ℤ => if hz : z ≠ 0 then (has_support h hz).choose else 0
  have hs (z) (hz : z ≠ 0) : Supports K z (U z) := by
    simp only [U,dif_pos hz]
    exact (has_support h hz).choose_spec
  refine ⟨fun z => if index z < index (-z) then U z else -U (-z),?_⟩
  intro z hz
  have ne : index z ≠ index (-z) := by
    intro he
    apply hz
    funext i
    have hq := congrFun (hi he) i
    simp only [Pi.neg_apply] at hq
    change z i = 0
    omega
  constructor
  · by_cases he : index z < index (-z)
    · simpa only [if_pos he] using hs _ hz
    · simp only [if_neg he]
      simpa only [neg_neg] using (hs _ (neg_ne_zero.mpr hz)).opposite
  · rcases lt_or_gt_of_ne ne with hlt|hgt
    · simp [hlt,not_lt.mpr hlt.le]
    · simp [hgt,not_lt.mpr hgt.le]

theorem Supports.flat {u : Eucl (k+1)} (hu : Supports K z u) :
    ∃ d, ∀ x ∈ face K z, linearForm u x = d := by
  obtain ⟨_,d,h1,h2⟩ := hu
  exact ⟨d,fun x hx => (h1 x hx.1).antisymm (h2 x hx.2)⟩

theorem Supports.has_nonzero {u : Eucl (k+1)} (hu : Supports K z u) :
    ∃ i, u i ≠ 0 := by
  by_contra! hl
  have hz : u = 0 := by ext i; exact hl i
  have hc := hu.1
  rw [hz,norm_zero] at hc
  exact zero_ne_one hc

#print axioms support_family

end Slicing

end

end IntegerLatticeTiles

end
