import FlatCuts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import HeatMass
import SpatialDeriv
import ScoreIdentity

section

/-!
Cosine weighting for integration over an arbitrary compact subset of
an interface. Triple junctions have zero area because their projection
is null in each coordinate direction.
-/

open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace IntegerLatticeTiles
noncomputable section
namespace Slicing

variable {k : ℕ} {K : Set (Eucl (k+1))} {z w : Fin (k+1) → ℤ}
    {i : Fin (k+1)} {u : Eucl (k+1)} {F : Set (Vec (k+1))} {d : ℝ}

theorem projected_measure (hu : ‖u‖ = 1) (hf : IsCompact F)
    (flat : ∀ x ∈ F, linearForm u x = d) (hi : u i ≠ 0) :
    volume.restrict (drop i '' F) =
      ENNReal.ofReal |u i| • ((area k).restrict F).map (drop i) := by
  have ce := drop_continuous i
  let μ : Measure (Vec k) := volume.restrict (drop i '' F)
  let ν : Measure (Vec k) := ENNReal.ofReal |u i| • ((area k).restrict F).map (drop i)
  have good (A : Set (Vec k)) (hc : IsClosed A) : μ A = ν A := by
    have hs := hf.inter_left (hc.preimage ce)
    have ht := projection_area hu hs (fun x hx => flat x hx.2) hi
    rw [Set.image_preimage_inter] at ht
    simp only [μ,ν,Measure.smul_apply,Measure.map_apply ce.measurable hc.measurableSet,
      Measure.restrict_apply hc.measurableSet,Measure.restrict_apply (ce.measurable hc.measurableSet)]
    exact ht
  letI : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact (hf.image ce).measure_lt_top⟩
  change μ = ν
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
  · exact good
  · exact good _ isClosed_univ
  · rw [BorelSpace.measurable_eq (α := Vec k),borel_eq_generateFrom_isClosed]

theorem projected_integral (hu : ‖u‖ = 1) (hf : IsCompact F)
    (flat : ∀ x ∈ F, linearForm u x = d) (hi : u i ≠ 0)
    (g : Vec k → ℝ) (cg : Continuous g) :
    (∫ p in drop i '' F, g p) = |u i| * ∫ x in F, g (drop i x) ∂area k := by
  rw [projected_measure hu hf flat hi,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,
    integral_map (drop_continuous i).measurable.aemeasurable cg.aestronglyMeasurable]

theorem negligible_intersection (h : IsIntegerTile K) (hz : z ≠ 0)
    (hw : w ≠ 0) (hne : z ≠ w) : area k (face K z ∩ face K w) = 0 := by
  obtain ⟨u,hu⟩ := has_support h hz
  obtain ⟨d,hd⟩ := hu.flat
  obtain ⟨i,hi⟩ := hu.has_nonzero
  have hs := (face_compact h z).inter_right (face_compact h w).isClosed
  have he := projection_area hu.1 hs (fun x hx => hd x hx.1) hi
  have hp : ∀ᵐ p ∂volume, p ∉ drop i '' (face K z ∩ face K w) := by
    filter_upwards [good_ae h i] with p hg
    rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact hne (unique_neighbour h hg hz hw hx hy)
  have h0 : volume (drop i '' (face K z ∩ face K w)) = 0 := by
    simpa only [not_not] using (ae_iff.mp hp)
  rw [h0,eq_comm,mul_eq_zero] at he
  exact he.resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr hi))

theorem face_finite (h : IsIntegerTile K) (hz : z ≠ 0) : area k (face K z) ≠ ∞ := by
  obtain ⟨u,hu⟩ := has_support h hz
  obtain ⟨_,hd⟩ := hu.flat
  exact flat_finite hu.1 (face_compact h z) hd

def shifts (h : IsIntegerTile K) := (neighbours_finite h).toFinset

theorem mem_shifts (h : IsIntegerTile K) : z ∈ shifts h ↔ z ∈ neighbours K :=
  Set.Finite.mem_toFinset _

theorem face_sum (h : IsIntegerTile K) :
    (∑ z ∈ shifts h, area k (face K z)) = area k (frontier (coordinates K)) := by
  have e : frontier (coordinates K) = ⋃ z ∈ shifts h, face K z := by
    simp_rw [mem_shifts h]
    exact boundary_cells h
  rw [e]
  symm
  apply measure_biUnion_finset₀ _ (fun z _ => (face_compact h z).measurableSet.nullMeasurableSet)
  intro z hz w hw hne
  exact negligible_intersection h ((mem_shifts h).mp hz).1 ((mem_shifts h).mp hw).1 hne

theorem face_sum_real (h : IsIntegerTile K) :
    (∑ z ∈ shifts h, ((area k) (face K z)).toReal) = normalizedArea K := by
  rw [← boundary_area,← face_sum h,ENNReal.toReal_sum]
  exact fun _ hz => face_finite h ((mem_shifts h).mp hz).1

theorem finite_boundary (h : IsIntegerTile K) : area k (frontier (coordinates K)) ≠ ∞ := by
  rw [← face_sum h]
  exact (ENNReal.sum_lt_top.mpr fun z hz => lt_top_iff_ne_top.mpr
    (face_finite h ((mem_shifts h).mp hz).1)).ne

#print axioms projected_measure
#print axioms face_sum_real

end Slicing

end

end IntegerLatticeTiles

end

section

/-!
The cut of the tile along a typical line is empty or a nontrivial closed
interval. Its endpoints are assigned to unique neighbours. The sign of
the normal component tells the two endpoints apart.
-/

open Set MeasureTheory Filter
open scoped Topology

namespace IntegerLatticeTiles
noncomputable section
namespace Slicing

variable {k : ℕ} {K : Set (Eucl (k+1))} {z : Fin (k+1) → ℤ}
    {i : Fin (k+1)} {u : Eucl (k+1)} {p : Vec k}

def segmentSet (K : Set (Eucl (k+1))) (i : Fin (k+1)) (p : Vec k) :=
  {s | along i p s ∈ coordinates K}

theorem cut_continuous (i : Fin (k+1)) (p : Vec k) : Continuous (along i p) :=
  (along_continuous i).comp (continuous_id.prodMk continuous_const)

theorem segment_compact (h : IsIntegerTile K) (i : Fin (k+1)) (p : Vec k) :
    IsCompact (segmentSet K i p) := by
  have e : segmentSet K i p = (fun x => x i) '' (coordinates K ∩ (drop i ⁻¹' {p})) := by
    ext s
    constructor
    · intro hs
      exact ⟨along i p s,⟨hs,drop_along _ _ _⟩,along_at _ _ _⟩
    · rintro ⟨x,⟨hx,he⟩,rfl⟩
      change drop i x = p at he
      change along i p _ ∈ coordinates K
      rwa [← he,rebuild]
  rw [e]
  exact ((coordinates_compact h).inter_right
    (isClosed_singleton.preimage (drop_continuous i))).image (continuous_apply i)

theorem segment_convex (h : IsIntegerTile K) (i : Fin (k+1)) (p : Vec k) :
    Convex ℝ (segmentSet K i p) := by
  intro s hs t ht a b ha hb he
  have e : along i p (a • s + b • t) = a • along i p s + b • along i p t := by
    apply funext
    rw [i.forall_iff_succAbove]
    constructor
    · simp
    · intro j
      simp only [along_off,Pi.add_apply,Pi.smul_apply,← add_smul,he,one_smul]
  change along i p _ ∈ coordinates K
  rw [e]
  exact coordinates_convex h hs ht ha hb he

theorem segment_open_hit (hg : good K i p) (hp : p ∈ drop i '' coordinates K) :
    ∃ s, along i p s ∈ interior (coordinates K) := by
  have ht := hg 0 (by rwa [cell_zero])
  rw [cell_zero] at ht
  obtain ⟨x,hx,rfl⟩ := ht
  exact ⟨x i,by rwa [rebuild]⟩

theorem segment_endpoints (h : IsIntegerTile K) (hg : good K i p)
    (hp : p ∈ drop i '' coordinates K) : ∃ l r : ℝ, l < r ∧
    segmentSet K i p = Icc l r ∧ along i p l ∈ frontier (coordinates K) ∧
    along i p r ∈ frontier (coordinates K) := by
  obtain ⟨s,hs⟩ := segment_open_hit hg hp
  let A := segmentSet K i p
  have hA : A.Nonempty := ⟨s,show along i p s ∈ coordinates K from interior_subset hs⟩
  have e : A = Icc (sInf A) (sSup A) :=
    eq_Icc_of_connected_compact ((segment_convex h _ _).isConnected hA) (segment_compact h _ _)
  have interior_hit (v : ℝ) (hv : along i p v ∈ interior (coordinates K)) :
      sInf A < v ∧ v < sSup A := by
    have hw : v ∈ interior A :=
      mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((cut_continuous i p).continuousAt (isOpen_interior.mem_nhds hv))
        (fun u hx => show along i p u ∈ coordinates K from interior_subset hx))
    rw [e,interior_Icc] at hw
    exact hw
  have lt := (interior_hit s hs).1.trans (interior_hit s hs).2
  have h1 : sInf A ∈ A := (Set.ext_iff.mp e _).mpr (left_mem_Icc.mpr lt.le)
  have h2 : sSup A ∈ A := (Set.ext_iff.mp e _).mpr (right_mem_Icc.mpr lt.le)
  change along i p (sInf A) ∈ coordinates K at h1
  change along i p (sSup A) ∈ coordinates K at h2
  exact ⟨_,_,lt,e,⟨subset_closure h1,fun hi =>
    (lt_irrefl _) (interior_hit _ hi).1⟩,⟨subset_closure h2,fun hi =>
    (lt_irrefl _) (interior_hit _ hi).2⟩⟩

theorem interior_below {d : ℝ} (hd : ∀ x ∈ coordinates K, linearForm u x ≤ d)
    (hu : ‖u‖ = 1) {x : Vec (k+1)} (hx : x ∈ interior (coordinates K)) :
    linearForm u x < d := by
  have cc : Continuous (fun s : ℝ => x + s • coord _ u) := by fun_prop
  have h0 : x + (0:ℝ) • coord _ u ∈ interior (coordinates K) := by simpa using hx
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • coord _ u ∈ interior (coordinates K) :=
    (cc.continuousAt.tendsto.eventually (isOpen_interior.eventually_mem h0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s,hs,hp⟩ := (he.and self_mem_nhdsWithin).exists
  have hle := hd _ (interior_subset hs)
  have e : linearForm u (coord _ u) = 1 := by
    rw [linearForm,(coord _).symm_apply_apply,real_inner_self_eq_norm_sq,hu,one_pow]
  rw [form_add,form_smul,e] at hle
  change 0 < s at hp
  linarith

theorem support_line (hu : Supports K z u) {t : ℝ} (ht : along i p t ∈ face K z)
    (s : ℝ) (hs : along i p s ∈ coordinates K) : (s-t)*u i ≤ 0 := by
  obtain ⟨_,d,h1,h2⟩ := hu
  have e : along i p s = along i p t + (s-t) • axis i := by
    conv_lhs => rw [eq_add_axis i (x := along i p t) (y := along i p s) (by simp)]
    rw [along_at,along_at]
  have le := h1 _ hs
  rw [e,form_add,form_smul,form_axis] at le
  linarith only [le,h2 _ ht.2]

theorem support_transverse (hg : good K i p) (hu : Supports K z u)
    (hp : p ∈ drop i '' face K z) : u i ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨s,hs⟩ := segment_open_hit hg (mem_image_of_mem _ hx.1)
  obtain ⟨hn,d,h1,h2⟩ := hu
  have lt := interior_below h1 hn hs
  intro hi
  rw [show along i (drop i x) s = x + (s-x i) • axis i by
    rw [← along_add,show x i+(s-x i)=s by ring],form_add,form_smul,form_axis,hi,
    mul_zero,add_zero] at lt
  exact (not_le.mpr lt) (h2 _ hx.2)

theorem which_end (hg : good K i p) (hu : Supports K z u)
    {l r t : ℝ} (hc : segmentSet K i p = Icc l r)
    (ht : along i p t ∈ face K z) :
    (t = l ∧ u i < 0) ∨ (t = r ∧ 0 < u i) := by
  have he : t ∈ segmentSet K i p := ht.1
  have hlr : t ∈ Icc l r := hc ▸ he
  have ht0 : l ≤ r := hlr.1.trans hlr.2
  have hl : l ∈ segmentSet K i p := (Set.ext_iff.mp hc _).mpr (left_mem_Icc.mpr ht0)
  have hr : r ∈ segmentSet K i p := (Set.ext_iff.mp hc _).mpr (right_mem_Icc.mpr ht0)
  have ne := support_transverse hg hu ⟨_,ht,drop_along _ _ _⟩
  rcases lt_or_gt_of_ne ne with hn | hp
  · refine .inl ⟨le_antisymm (le_of_not_gt ?_) hlr.1,hn⟩
    intro hlt
    exact (not_lt.mpr (support_line hu ht l hl)) (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hn)
  · refine .inr ⟨le_antisymm hlr.2 (le_of_not_gt ?_),hp⟩
    intro hlt
    exact (not_lt.mpr (support_line hu ht r hr)) (mul_pos (sub_pos.mpr hlt) hp)

#print axioms segment_endpoints
#print axioms which_end

end Slicing

end

end IntegerLatticeTiles

end

section

/-!
For a fixed coordinate a test function on a flat interface becomes
a function on its projection. Its unsigned integral uses the cosine,
and the sign of the normal gives the oriented integral.
-/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace IntegerLatticeTiles
noncomputable section
namespace Slicing

variable {k : ℕ} {K : Set (Eucl (k+1))}
    {i : Fin (k+1)} {z : Fin (k+1) → ℤ} {u : Eucl (k+1)}

def facePoint (i : Fin (k+1)) (u : Eucl (k+1)) (d : ℝ) (p : Vec k) :=
  along i p ((d-linearForm u (along i p 0))/u i)

theorem facePoint_continuous (i : Fin (k+1)) (u : Eucl (k+1)) (d : ℝ) :
    Continuous (facePoint i u d) := by
  have v : Continuous (fun p : Vec k => along i p 0) :=
    (along_continuous i).comp (continuous_const.prodMk continuous_id)
  have w : Continuous (fun p => linearForm u (along i p 0)) :=
    continuous_const.inner ((coord _).symm.continuous.comp v)
  exact (along_continuous i).comp
    (((continuous_const.sub w).div_const (u i)).prodMk continuous_id)

theorem facePoint_eq {x : Vec (k+1)} {d : ℝ}
    (hd : linearForm u x = d) (hi : u i ≠ 0) :
    facePoint i u d (drop i x) = x := by
  have e : along i (drop i x) 0 = x + (-x i) • axis i := by
    rw [← along_add,add_neg_cancel]
  unfold facePoint
  rw [e, form_add,form_smul,form_axis,hd,
      show (d-(d+ -x i*u i))/u i = x i by field_simp,rebuild]

def view (K : Set (Eucl (k+1))) (i : Fin (k+1))
    (z : Fin (k+1) → ℤ) (u : Eucl (k+1)) (d : ℝ)
    (f : Vec (k+1) → ℝ) : Vec k → ℝ :=
  (drop i '' face K z).indicator (fun p => f (facePoint i u d p))

theorem view_integrable (h : IsIntegerTile K) (i : Fin (k+1))
    (z : Fin (k+1) → ℤ) (u : Eucl (k+1)) (d : ℝ)
    {f : Vec (k+1) → ℝ} (cf : Continuous f) :
    Integrable (view K i z u d f) := by
  have hc := (face_compact h z).image (drop_continuous i)
  exact ((cf.comp (facePoint_continuous i u d)).continuousOn.integrableOn_compact hc).integrable_indicator
    hc.measurableSet

theorem view_at {p : Vec k} {x : Vec (k+1)} {d : ℝ}
    (hg : good K i p) (hu : Supports K z u)
    (hd : ∀ x ∈ face K z, linearForm u x = d) (hx : x ∈ face K z)
    (he : drop i x = p) (f : Vec (k+1) → ℝ) :
    view K i z u d f p = f x := by
  have hp : p ∈ drop i '' face K z := ⟨x,hx,he⟩
  have hi := support_transverse hg hu hp
  rw [view,indicator_of_mem hp,← he,facePoint_eq (hd x hx) hi]

theorem view_integral (h : IsIntegerTile K) (i : Fin (k+1)) (hu : Supports K z u)
    {d : ℝ} (hd : ∀ x ∈ face K z, linearForm u x = d)
    {f : Vec (k+1) → ℝ} (cf : Continuous f) :
    (∫ p, view K i z u d f p) = |u i| * ∫ x in face K z, f x ∂area k := by
  have hf := face_compact h z
  by_cases hi : u i = 0
  · rw [hi,abs_zero,zero_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [good_ae h i] with p hp
    exact indicator_of_not_mem (fun he => support_transverse hp hu he hi) _
  rw [view,integral_indicator (hf.image (drop_continuous i)).measurableSet]
  rw [projected_integral hu.1 hf hd hi (fun p => f (facePoint i u d p))
    (cf.comp (facePoint_continuous i u d))]
  congr 1
  apply setIntegral_congr_fun hf.measurableSet
  intro x hx
  exact congrArg f (facePoint_eq (hd x hx) hi)

structure Faces (K : Set (Eucl (k+1))) where
  tile : IsIntegerTile K
  N : (Fin (k+1) → ℤ) → Eucl (k+1)
  d : (Fin (k+1) → ℤ) → ℝ
  normal : ∀ z ≠ 0, Supports K z (N z)
  flip : ∀ z ≠ 0, N (-z) = -N z
  eq : ∀ z ≠ 0, ∀ x ∈ face K z, linearForm (N z) x = d z

theorem faces_exist (h : IsIntegerTile K) : Nonempty (Faces K) := by
  classical
  obtain ⟨N,hN⟩ := support_family h
  have e (z : Fin (k+1) → ℤ) : ∃ d, z ≠ 0 → ∀ x ∈ face K z, linearForm (N z) x = d := by
    by_cases h0 : z = 0
    · exact ⟨0,fun hn => (hn h0).elim⟩
    obtain ⟨d,hd⟩ := (hN z h0).1.flat
    exact ⟨d,fun _ => hd⟩
  choose d hd using e
  exact ⟨⟨h,N,d,fun z hz => (hN z hz).1,fun z hz => (hN z hz).2,hd⟩⟩

namespace Faces

variable (A : Faces K)

def indexes (A : Faces K) := shifts A.tile

theorem active (hz : z ∈ A.indexes) : z ≠ 0 := ((mem_shifts A.tile).mp hz).1

theorem incident {x : Vec (k+1)} (hx : x ∈ frontier (coordinates K)) :
    ∃ z ∈ A.indexes, x ∈ face K z := by
  obtain ⟨z,hz,he⟩ := exists_interface A.tile hx
  exact ⟨z,(mem_shifts _).mpr hz,he⟩

def traceAt (A : Faces K) (i : Fin (k+1)) (f : Vec (k+1) → ℝ)
    (z : Fin (k+1) → ℤ) (p : Vec k) :=
  view K i z (A.N z) (A.d z) f p

def orient (r : ℝ) : ℝ := if r < 0 then -1 else 1

theorem orient_abs (r : ℝ) : orient r * |r| = r := by
  by_cases hr : r < 0
  · simp [orient,hr,abs_of_neg hr]
  · simp [orient,hr,abs_of_nonneg (not_lt.mp hr)]

theorem endpoints (i : Fin (k+1)) {p : Vec k} (hg : good K i p)
    {l r : ℝ} (lt : l < r) (hc : segmentSet K i p = Icc l r)
    (hl : along i p l ∈ frontier (coordinates K))
    (hr : along i p r ∈ frontier (coordinates K)) :
    ∃ z ∈ A.indexes, ∃ w ∈ A.indexes, z ≠ w ∧ A.N z i < 0 ∧ 0 < A.N w i ∧
      along i p l ∈ face K z ∧ along i p r ∈ face K w ∧
      ∀ v ∈ A.indexes, p ∈ drop i '' face K v → v = z ∨ v = w := by
  obtain ⟨z,hz,ez⟩ := A.incident hl
  obtain ⟨w,hw,ew⟩ := A.incident hr
  have nl := ((which_end hg (A.normal z (A.active hz)) hc ez).resolve_right
    (fun e => lt.ne e.1)).2
  have nr := ((which_end hg (A.normal w (A.active hw)) hc ew).resolve_left
    (fun e => lt.ne e.1.symm)).2
  have ne : z ≠ w := fun e => not_lt_of_ge nr.le (e ▸ nl)
  refine ⟨z,hz,w,hw,ne,nl,nr,ez,ew,?_⟩
  rintro v hv ⟨x,hx,hp⟩
  have e : along i p (x i) = x := by rw [← hp,rebuild]
  have h' : along i p (x i) ∈ face K v := by rwa [e]
  rcases which_end hg (A.normal v (A.active hv)) hc h' with ⟨eq,_⟩|⟨eq,_⟩
  · rw [eq] at h'
    exact .inl (unique_neighbour A.tile (i := i) (by rwa [drop_along]) (A.active hv)
      (A.active hz) h' ez)
  · rw [eq] at h'
    exact .inr (unique_neighbour A.tile (i := i) (by rwa [drop_along]) (A.active hv)
      (A.active hw) h' ew)

theorem trace_sum (i : Fin (k+1)) {p : Vec k} (hg : good K i p)
    {l r : ℝ} (lt : l < r) (hc : segmentSet K i p = Icc l r)
    (hl : along i p l ∈ frontier (coordinates K))
    (hr : along i p r ∈ frontier (coordinates K))
    (f : Vec (k+1) → ℝ) (a b : ℝ) :
    (∑ v ∈ A.indexes, (if A.N v i < 0 then a else b) * A.traceAt i f v p) =
      a * f (along i p l) + b * f (along i p r) := by
  classical
  obtain ⟨z,hz,w,hw,ne,nl,nr,ez,ew,only⟩ := A.endpoints i hg lt hc hl hr
  have hs : ({z,w} : Finset _) ⊆ A.indexes := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> assumption
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_insert (by simp [ne]),Finset.sum_singleton,if_pos nl,if_neg (not_lt.mpr nr.le),
        traceAt,traceAt,view_at hg (A.normal z (A.active hz)) (A.eq z (A.active hz))
          ez (drop_along _ _ _) f,
        view_at hg (A.normal w (A.active hw)) (A.eq w (A.active hw))
          ew (drop_along _ _ _) f]
  · intro v hv hn
    have he : p ∉ drop i '' face K v := by
      intro he
      apply hn
      simpa only [Finset.mem_insert,Finset.mem_singleton] using only v hv he
    rw [traceAt,view,indicator_of_not_mem he,mul_zero]

theorem trace_missing (i : Fin (k+1)) {p : Vec k} (hp : p ∉ drop i '' coordinates K)
    (f : Vec (k+1) → ℝ) (z : Fin (k+1) → ℤ) : A.traceAt i f z p = 0 := by
  have hn : p ∉ drop i '' face K z := fun he => hp (image_mono inter_subset_left he)
  rw [traceAt,view,indicator_of_not_mem hn]

#print axioms trace_sum

end Faces
end Slicing

end

end IntegerLatticeTiles

end

section

/-!
One-coordinate divergence on a convex integer tile, by Fubini and
the fundamental theorem of calculus. The test on each line uses
both endpoints of the same section of the tile.
-/

open MeasureTheory Set Filter
namespace IntegerLatticeTiles
noncomputable section
namespace Slicing

variable {k : ℕ} {K : Set (Eucl (k+1))} {t : ℝ}

theorem integral_lines (i : Fin (k+1)) {f : Vec (k+1) → ℝ} (hi : Integrable f) :
    (∫ x, f x) = ∫ p : Vec k, ∫ s : ℝ, f (along i p s) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have mp : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hv : Integrable (f ∘ e) (volume.prod volume) := (mp.integrable_comp_emb e.measurableEmbedding).mpr hi
  exact (mp.integral_comp' f).symm.trans (integral_prod_symm _ hv)

theorem section_integral (h : IsIntegerTile K) (i : Fin (k+1)) {g : Vec (k+1) → ℝ}
    (cg : Continuous g) : (∫ x in coordinates K, g x) =
    ∫ p : Vec k, ∫ s in segmentSet K i p, g (along i p s) := by
  have hc := coordinates_compact h
  have hi : Integrable ((coordinates K).indicator g) :=
    (cg.continuousOn.integrableOn_compact hc).integrable_indicator hc.measurableSet
  rw [← integral_indicator hc.measurableSet,integral_lines i hi]
  have eq (p : Vec k) (s : ℝ) :
      (coordinates K).indicator g (along i p s) =
      (segmentSet K i p).indicator (fun u => g (along i p u)) s := by
    simp only [indicator,segmentSet,mem_setOf_eq]
  simp_rw [eq,integral_indicator (segment_compact h i _).measurableSet]

namespace Faces

variable (A : Faces K)

theorem sum_trace_integral (i : Fin (k+1)) {f : Vec (k+1) → ℝ} (cf : Continuous f)
    (w : (Fin (k+1) → ℤ) → ℝ) :
    (∫ p, ∑ z ∈ A.indexes, w z * A.traceAt i f z p) =
    ∑ z ∈ A.indexes, (w z * |A.N z i|) * ∫ x in face K z, f x ∂area k := by
  unfold traceAt
  rw [integral_finset_sum A.indexes (fun z _ =>
    (view_integrable A.tile i z (A.N z) (A.d z) cf).const_mul (w z))]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [integral_const_mul,
    view_integral A.tile i (A.normal z (A.active hz)) (A.eq z (A.active hz)) cf,mul_assoc]

theorem divergence (i : Fin (k+1)) {f g : Vec (k+1) → ℝ} (cf : Continuous f)
    (cg : Continuous g)
    (hg : ∀ p : Vec k, ∀ s, HasDerivAt (fun u => f (along i p u)) (g (along i p s)) s) :
    (∫ x in coordinates K, g x) =
      ∑ z ∈ A.indexes, A.N z i * ∫ x in face K z, f x ∂area k := by
  have hv := A.sum_trace_integral i cf (fun z => orient (A.N z i))
  simp only [orient_abs] at hv
  rw [section_integral A.tile i cg,← hv]
  apply integral_congr_ae
  filter_upwards [good_ae A.tile i] with p hp
  by_cases hit : p ∈ drop i '' coordinates K
  · obtain ⟨l,r,lt,hc,hl,hr⟩ := segment_endpoints A.tile hp hit
    have eq := A.trace_sum i hp lt hc hl hr f (-1) 1
    change (∫ s in segmentSet K i p, g (along i p s)) =
      ∑ z ∈ A.indexes, (if A.N z i < 0 then -1 else 1) * A.traceAt i f z p
    rw [eq,hc,setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le lt.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => f (along i p s)) (f' := fun s => g (along i p s))
      (fun s _ => hg p s) ((cg.comp (cut_continuous i p)).intervalIntegrable _ _)]
    ring
  · have he : segmentSet K i p = ∅ :=
      eq_empty_of_forall_not_mem fun t ht => hit ⟨_,ht,drop_along i p t⟩
    simp [he,A.trace_missing i hit]

theorem kernel_derivative (i : Fin (k+1)) (p : Vec k) (t s : ℝ) (y : Vec (k+1)) :
    HasDerivAt (fun r => kernel t (y-along i p r))
      (kernel t (y-along i p s) * ((y i-s)/t)) s := by
  have e (r : ℝ) : slide (along i p 0) i r = along i p r := by
    apply funext
    rw [i.forall_iff_succAbove]
    exact ⟨by simp,fun j => by simp [slide,Fin.succAbove_ne]⟩
  have hd := (weight_slide_deriv (along i p 0) y i s t).const_mul (amplitude t^(k+1))
  simp_rw [e,along_at] at hd
  simp only [kernel,mul_assoc]
  exact hd

include A in
theorem flux_integral (i : Fin (k+1)) (t : ℝ) (y : Vec (k+1)) :
    (∫ x in coordinates K, kernel t (y-x) * ((y i-x i)/t)) =
      heatDensity K t y * ((y i - posteriorMean K t y i)/t) := by
  have hc := coordinates_compact A.tile
  have cw := weight_continuous t y
  simp_rw [kernel_symm t y]
  change (∫ x in coordinates K, (amplitude t ^ (k+1) * weight t y x) * ((y i-x i)/t)) = _
  simp_rw [mul_assoc,integral_const_mul,← mul_div_assoc,integral_div,mul_sub]
  have hn := (normalizer_pos A.tile t y).ne'
  rw [integral_sub ((cw.mul continuous_const).continuousOn.integrableOn_compact hc)
      ((cw.mul (continuous_apply i)).continuousOn.integrableOn_compact hc),
    integral_mul_const,heatDensity,← weighted_mean]
  change amplitude t ^ (k+1) * ((normalizer K t y * y i - _) / t) = _
  have aux (a b c z t : ℝ) (hz : z ≠ 0) :
      a * ((z*b-c)/t) = (a*z*b - a*z*(c/z))/t := by
    have e : z * (c/z) = c := by field_simp
    rw [mul_assoc a z (c/z),e]
    ring
  exact aux _ _ _ _ _ hn

theorem gaussian_flux (i : Fin (k+1)) (t : ℝ) (y : Vec (k+1)) :
    (∑ z ∈ A.indexes, A.N z i * ∫ x in face K z, kernel t (y-x) ∂area k) =
      heatDensity K t y * ((y i-posteriorMean K t y i)/t) := by
  have cf : Continuous (fun x => kernel t (y-x)) :=
    (kernel_continuous _).comp (continuous_const.sub continuous_id)
  have ci : Continuous (fun x : Vec (k+1) => (y i-x i)/t) := by fun_prop
  have cg := cf.mul ci
  rw [← A.flux_integral i t y]
  symm
  apply A.divergence i cf cg
  intro p s
  rw [along_at]
  exact kernel_derivative i p t s y

#print axioms gaussian_flux
end Faces
end Slicing

end

end IntegerLatticeTiles

end

section

/-!
A translated Gaussian has bounded area integral uniformly in the
translation. The estimate counts at most two transverse endpoints per
line in each coordinate direction.
-/

open MeasureTheory Set Filter
namespace IntegerLatticeTiles
noncomputable section
namespace Slicing

variable {k : ℕ} {K : Set (Eucl (k+1))} {t : ℝ}

theorem projection_bound (i : Fin (k+1)) (ht : 0 < t) (x y : Vec (k+1)) :
    kernel t (y-x) ≤ amplitude t * kernel t (drop i y-drop i x) := by
  have he : densityOne t (y i-x i) ≤ amplitude t := by
    unfold densityOne
    have le : Real.exp (-((y i-x i)^2)/(2*t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact mul_le_of_le_one_right (amplitude_pos _).le le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he
    (kernel_pos t (drop i y-drop i x)).le)
  rw [kernel_prod,i.prod_univ_succAbove,kernel_prod]
  rfl

theorem reflected_unit (ht : 0 < t) (y : Vec k) : (∫ p, kernel t (y-p)) = 1 := by
  simp_rw [kernel_symm t y]
  exact kernel_translate ht y

theorem unit_sq (u : Eucl (k+1)) (hu : ‖u‖ = 1) : ∑ i, (u i)^2 = 1 := by
  have e := congrArg (fun s : ℝ => s^2) hu
  simp only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs,Real.sq_sqrt
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), one_pow] at e
  exact e

theorem unit_taxicab (u : Eucl (k+1)) (hu : ‖u‖ = 1) : 1 ≤ ∑ i, |u i| := by
  rw [← unit_sq _ hu]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : (u i)^2 ≤ 1 := (Finset.single_le_sum (f := fun j => (u j)^2)
    (fun _ _ => sq_nonneg _) hi).trans (unit_sq _ hu).le
  have he : |u i| ≤ 1 := by nlinarith only [sq_abs (u i),hi']
  rw [← sq_abs,pow_two]
  exact mul_le_of_le_one_right (abs_nonneg _) he

namespace Faces

variable (A : Faces K)

def surfaceKernel (K : Set (Eucl (k+1))) (t : ℝ) (y : Vec (k+1)) (z : Fin (k+1) → ℤ) :=
  ∫ x in face K z, kernel t (y-x) ∂area k

theorem surfaceKernel_nonneg (K : Set (Eucl (k+1))) (t : ℝ) (y : Vec (k+1))
    (z : Fin (k+1) → ℤ) : 0 ≤ surfaceKernel K t y z :=
  integral_nonneg fun _ => (kernel_pos _ _).le

theorem projection_sum (i : Fin (k+1)) (ht : 0 < t) (y : Vec (k+1)) :
    (∑ z ∈ A.indexes, |A.N z i| * surfaceKernel K t y z) ≤ 2*amplitude t := by
  let f := fun x : Vec (k+1) => kernel t (y-x)
  have cf : Continuous f := (kernel_continuous _).comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun p => ∑ z ∈ A.indexes, A.traceAt i f z p) :=
    integrable_finset_sum _ (fun z _ => view_integrable A.tile i _ _ _ cf)
  have hu := reflected_unit ht (drop i y)
  have hj := (Integrable.of_integral_ne_zero (hu.trans_ne one_ne_zero)).const_mul (2*amplitude t)
  have he := A.sum_trace_integral i cf (fun _ => 1)
  simp only [one_mul] at he
  change (∑ z ∈ A.indexes, |A.N z i| * ∫ x in face K z, f x ∂area k) ≤ _
  rw [← he]
  calc
    _ ≤ ∫ p, (2*amplitude t) * kernel t (drop i y-p) := by
      apply integral_mono_ae hi hj
      filter_upwards [good_ae A.tile i] with p hp
      change (∑ z ∈ A.indexes, A.traceAt i f z p) ≤ _
      by_cases hit : p ∈ drop i '' coordinates K
      · obtain ⟨l,r,lt,hc,hl,hr⟩ := segment_endpoints A.tile hp hit
        have e := A.trace_sum i hp lt hc hl hr f 1 1
        simp only [ite_self,one_mul] at e
        have h1 := projection_bound i ht (along i p l) y
        have h2 := projection_bound i ht (along i p r) y
        rw [drop_along] at h1 h2
        rw [e]
        dsimp only [f]
        linarith only [h1,h2]
      · simp only [A.trace_missing i hit,Finset.sum_const_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (amplitude_pos _).le) (kernel_pos _ _).le
    _ = _ := by rw [integral_const_mul,hu,mul_one]

theorem boundary_bound (ht : 0 < t) (y : Vec (k+1)) :
    ∑ z ∈ A.indexes, surfaceKernel K t y z ≤ 2*((k:ℝ)+1)*amplitude t := by
  calc
    _ ≤ ∑ z ∈ A.indexes, ∑ i, |A.N z i| * surfaceKernel K t y z := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← Finset.sum_mul]
      exact le_mul_of_one_le_left (surfaceKernel_nonneg _ _ _ _)
        (unit_taxicab _ (A.normal _ (A.active hz)).1)
    _ ≤ ∑ _ : Fin (k+1), 2*amplitude t := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => A.projection_sum i ht y
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring

theorem individual_bound (ht : 0 < t) (y : Vec (k+1)) {z : Fin (k+1) → ℤ}
    (hz : z ∈ A.indexes) :
    surfaceKernel K t y z ≤ 2*((k:ℝ)+1)*amplitude t :=
  (Finset.single_le_sum (f := surfaceKernel K t y) (fun z _ =>
    surfaceKernel_nonneg _ _ _ z) hz).trans (A.boundary_bound ht y)

#print axioms boundary_bound
end Faces
end Slicing

end

end IntegerLatticeTiles

end

section

/-!
The real-valued surface areas are obtained from finite Hausdorff
measures. Moving an equal-volume ball to the origin preserves both
the volume constraint and the area of the boundary.
-/

open MeasureTheory Set
open scoped ENNReal

namespace IntegerLatticeTiles
noncomputable section

open Slicing

variable {k : ℕ} {K : Set (Eucl (k+1))} {r : ℝ}

theorem tile_boundary_finite (h : IsIntegerTile K) :
    Measure.hausdorffMeasure (k:ℝ) (frontier K) ≠ ∞ := by
  have e : (coord (k+1)).symm '' frontier (coordinates K) = frontier K := by
    let f := (coord (k+1)).toHomeomorph
    change f.symm '' frontier (f '' K) = frontier K
    rw [← f.image_frontier]
    exact f.toEquiv.symm_image_image _
  have ht := finite_boundary h
  intro he
  rw [area_eq isClosed_frontier.measurableSet,e,he,
    ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at ht
  exact ht rfl

theorem ball_recenter (c : Eucl (k+1)) (r : ℝ) :
    volume (Metric.closedBall c r) = volume (Metric.closedBall (0 : Eucl (k+1)) r) ∧
    surfaceArea (Metric.closedBall c r) = surfaceArea (Metric.closedBall (0 : Eucl (k+1)) r) := by
  let T := Homeomorph.addRight c
  have hi : Isometry T := Isometry.of_dist_eq fun x y => by
    change dist (x+c) (y+c) = _
    rw [dist_eq_norm,dist_eq_norm,show x+c-(y+c) = x-y by abel]
  have he : T '' Metric.closedBall (0 : Eucl (k+1)) r = Metric.closedBall c r := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change y+c ∈ Metric.closedBall c r
      simpa [Metric.mem_closedBall,dist_eq_norm] using hy
    · intro hx
      exact ⟨x-c,by simpa [Metric.mem_closedBall,dist_eq_norm] using hx,sub_add_cancel _ _⟩
  rw [← he]
  constructor
  · change volume ((fun x => x + c) '' Metric.closedBall (0 : Eucl (k+1)) r) = _
    rw [image_add_right,measure_preimage_add_right]
  · rw [surfaceArea,surfaceArea,← T.image_frontier,
        hi.hausdorffMeasure_image (Or.inl (by positivity))]

theorem radius_positive (h : IsIntegerTile K) {c : Eucl (k+1)}
    (he : volume (Metric.closedBall c r) = volume K) : 0 < r := by
  rw [tile_volume h] at he
  by_contra! hn
  have sub : Metric.closedBall c r ⊆ {c} := by
    intro x hx
    exact dist_eq_zero.mp ((Metric.mem_closedBall.mp hx).trans hn |>.antisymm dist_nonneg)
  have hb := measure_mono (μ := volume) sub
  rw [he,measure_singleton] at hb
  exact (not_le.mpr (show (0 : ℝ≥0∞) < 1 by norm_num)) hb

#print axioms tile_boundary_finite
#print axioms ball_recenter
#print axioms radius_positive

end
end IntegerLatticeTiles

end

section

/-!
A positive-dimensional tile has positive boundary area. The
coordinate function has derivative one, so its flux equals the
volume of the tile. Zero boundary measure would force zero flux.
-/

open MeasureTheory Set
open scoped ENNReal

namespace IntegerLatticeTiles
noncomputable section

open Slicing

variable {k : ℕ} {K : Set (Eucl (k+1))}

theorem tile_surfaceArea_pos (h : IsIntegerTile K) : 0 < surfaceArea K := by
  obtain ⟨A⟩ := faces_exist h
  let i : Fin (k+1) := 0
  have hv := A.divergence i (continuous_apply i)
    (continuous_const (y := (1:ℝ))) (by
      intro p s
      simp only [along_at]
      exact hasDerivAt_id' s)
  rw [tile_average h] at hv
  have hpos : area k (frontier (coordinates K)) ≠ 0 := by
    intro hz
    have hz' (z) (mem : z ∈ A.indexes) : (area k).restrict (face K z) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_mono_null (face_frontier h (A.active mem)) hz)
    apply one_ne_zero (α := ℝ)
    refine hv.trans (Finset.sum_eq_zero ?_)
    intro z mem
    rw [hz' z mem,integral_zero_measure,mul_zero]
  have hp := ENNReal.toReal_pos hpos (finite_boundary h)
  rw [boundary_area,normalizedArea] at hp
  exact pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hp :
    0 < surfaceArea K * (areaScale (k + 1 - 1))⁻¹) (inv_nonneg.mpr (areaScale_pos _).le)

#print axioms tile_surfaceArea_pos

end
end IntegerLatticeTiles

end
