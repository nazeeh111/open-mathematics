import MarkedFlipCycle
import MeshInsertion

/-!
A small certificate for the halfspace description of a five-site
strict bipyramid. A signed relation identifies the six pairs of opposite
signs. For each such pair a row must expose the other three sites.
These finite incidence and sign tests imply the full halfspace equality
and the triangulation requirements on the far boundary.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip
open FiveSite

variable {ι : Type} {P : Points} {w v : Mass} {x : Space} {i j : Site}

/-- An affine representation permits negative coefficients. -/
structure AffineWeights (P : Points) (x : Space) (v : Mass) : Prop where
  total : ∑ i, v i = 1
  point : ∑ i, v i • P i = x

theorem AffineWeights.shift (h : AffineWeights P x v) (r : FiveSite.Relation P w)
    (t : ℝ) : AffineWeights P x (fun j => v j - t * w j) := by
  refine ⟨?_,?_⟩
  · rw [Finset.sum_sub_distrib,← Finset.mul_sum,h.total,r.total,mul_zero,sub_zero]
  · simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,h.point,r.balance,
      smul_zero,sub_zero]

theorem Signed.affine (h : Signed P w) (x : Space) : ∃ v, AffineWeights P x v := by
  have mem : x ∈ affineSpan ℝ (range P) := by rw [h.full]; trivial
  obtain ⟨a,one,eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype mem
  rw [Finset.affineCombination_eq_linear_combination _ _ _ one] at eq
  exact ⟨a,one,eq.symm⟩

theorem AffineWeights.in_span (h : AffineWeights P x v) {s : Finset Site}
    (supp : ∀ i, i ∉ s → v i = 0) :
    x ∈ affineSpan ℝ (↑(s.image P) : Set Space) := by
  have mass : ∑ i ∈ s, v i = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) (fun i _ ni => supp i ni)).trans h.total
  have bal : ∑ i ∈ s, v i • P i = x := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ s) ?_) h.point
    intro k _ hk
    rw [supp k hk, zero_smul]
  rw [Finset.coe_image, Set.image_eq_range]
  apply (mem_affineSpan_iff_eq_affineCombination ℝ Space).mpr
  have ht : ∑ a : s, v a = 1 := (s.sum_attach v).trans mass
  refine ⟨Finset.univ,fun a => v a,ht,?_⟩
  erw [Finset.affineCombination_eq_linear_combination _ (fun a : s => P a) _ ht]
  exact ((s.sum_attach (fun k => v k • P k)).trans bal).symm

/-- Signed volume information can be checked by the row's two
strict gaps, with equality at the three remaining sites. -/
structure FacetRows (P : Points) (w : Mass) (ι : Type) where
  signed : Signed P w
  strict : 0 < w 0
  first : ι → Site
  second : ι → Site
  signs : ∀ k, 0 < w (first k) ∧ w (second k) < 0
  pairs : ∀ i j, 0 < w i → w j < 0 → ∃ k, first k = i ∧ second k = j
  L : ι → Space →ₗ[ℝ] ℝ
  b : ι → ℝ
  row : ∀ k, L k (P (first k)) < b k ∧ L k (P (second k)) < b k ∧
    ∀ i, i ≠ first k → i ≠ second k → L k (P i) = b k

namespace FacetRows

variable (f : FacetRows P w ι)

def labels (k : ι) := (Finset.univ.erase (f.first k)) ∩ (Finset.univ.erase (f.second k))

def face (k : ι) := (f.labels k).image P

theorem mem_label (k : ι) (i : Site) :
    i ∈ f.labels k ↔ i ≠ f.first k ∧ i ≠ f.second k := by simp [labels]

theorem face_mem (k : ι) (i : Site) :
    P i ∈ f.face k ↔ i ≠ f.first k ∧ i ≠ f.second k := by
  rw [face,f.signed.inj.mem_finset_image,f.mem_label]

theorem face_sub (k : ι) : f.face k ⊆ vertices P := by
  intro y hy
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image_of_mem P (Finset.mem_univ a)

theorem face_card (k : ι) : (f.face k).card = 3 := by
  have ne : f.first k ≠ f.second k := by
    intro e
    have pos := (f.signs k).1
    rw [e] at pos
    exact (not_lt_of_ge pos.le) (f.signs k).2
  rw [face,labels,Finset.image_inter _ _ f.signed.inj]
  exact cell_inter_card f.signed.inj ne

theorem tight (k : ι) : ∀ y ∈ f.face k, f.L k y = f.b k := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  exact (f.row k).2.2 i ((f.mem_label k i).mp hi).1 ((f.mem_label k i).mp hi).2

theorem lower (k : ι) : ∀ y ∈ vertices P, y ∉ f.face k → f.L k y < f.b k := by
  intro y hy hn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  by_cases a : i = f.first k
  · rw [a]; exact (f.row k).1
  by_cases b : i = f.second k
  · rw [b]; exact (f.row k).2.1
  exact (hn ((f.face_mem k i).mpr ⟨a,b⟩)).elim

theorem deficit (k : ι) (hv : AffineWeights P x v) (zero : v (f.first k) = 0) :
    f.b k - f.L k x = v (f.second k) * (f.b k - f.L k (P (f.second k))) := by
  calc
    _ = ∑ i, v i * (f.b k - f.L k (P i)) := by
      have h := congrArg (f.L k) hv.point
      simp only [map_sum,map_smul,smul_eq_mul] at h
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv.total,one_mul, h]
    _ = _ := by
      rw [Finset.sum_eq_single (f.second k)]
      · intro i _ hi
        by_cases a : i = f.first k
        · rw [a,zero,zero_mul]
        rw [(f.row k).2.2 i a hi,sub_self,mul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim

theorem span (k : ι) :
    {x | f.L k x = f.b k} ⊆ (affineSpan ℝ (f.face k : Set Space) : Set Space) := by
  intro x hx
  obtain ⟨a,ha⟩ := f.signed.affine x
  let t := a (f.first k) / w (f.first k)
  let z : Mass := fun i => a i - t * w i
  have hz : AffineWeights P x z := ha.shift f.signed.toRelation t
  have za : z (f.first k) = 0 := sub_eq_zero.mpr
    (div_mul_cancel₀ _ (f.signs k).1.ne').symm
  have gap := f.deficit k hz za
  rw [show f.L k x = f.b k from hx, sub_self] at gap
  have zb := (mul_eq_zero.mp gap.symm).resolve_right (sub_pos.mpr (f.row k).2.1).ne'
  apply hz.in_span (s := f.labels k)
  intro i hi
  by_cases e : i = f.first k
  · rw [e,za]
  by_cases g : i = f.second k
  · rw [g,zb]
  exact (hi ((f.mem_label k i).mpr ⟨e,g⟩)).elim

theorem in_hull (h : ∀ k, f.L k x ≤ f.b k) : x ∈ convexHull ℝ (vertices P : Set Space) := by
  obtain ⟨a,ha⟩ := f.signed.affine x
  let s := Finset.univ.filter (fun j => 0 < w j)
  have hs : s.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.strict⟩⟩
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image (fun j => a j / w j) hs
  have wi := (Finset.mem_filter.mp hi).2
  let t := a i / w i
  let z : Mass := fun j => a j - t * w j
  have hz : AffineWeights P x z := ha.shift f.signed.toRelation t
  have zi : z i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ wi.ne').symm
  have nz (j : Site) : w j ≠ 0 := by
    fin_cases j
    · exact f.strict.ne'
    · exact f.signed.left.ne'
    · exact f.signed.right.ne'
    · exact f.signed.host.ne
    · exact f.signed.neighbor.ne
  have pos (j : Site) : 0 ≤ z j := by
    rcases lt_or_gt_of_ne (nz j) with neg | plus
    · obtain ⟨k,eq,eq'⟩ := f.pairs i j wi neg
      have e := f.deficit k hz (by rw [eq,zi])
      rw [eq'] at e
      have strict := (f.row k).2.1
      rw [eq'] at strict
      apply le_of_mul_le_mul_right _ (sub_pos.mpr strict)
      rw [zero_mul,← e]
      exact sub_nonneg.mpr (h k)
    · exact sub_nonneg.mpr ((le_div_iff₀ plus).mp
        (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,plus⟩)))
  have weight : Weights P x z := ⟨pos,hz.total,hz.point⟩
  rw [coe_vertices]
  exact weight.mem (fun j hn => (hn (Set.mem_range_self j)).elim)

def rows : HullRows (vertices P) ι where
  h := f.L
  b := f.b
  describes := by
    intro x
    refine ⟨?_,fun h => f.in_hull h⟩
    intro hx k
    have all : (vertices P : Set Space) ⊆ {y | f.L k y ≤ f.b k} := by
      intro y hy
      by_cases e : y ∈ f.face k
      · exact (f.tight k y e).le
      · exact (f.lower k y hy e).le
    exact convexHull_min all (convex_halfSpace_le (f.L k).isLinear _) hx

theorem opening (j : ι) : Opening f.rows j (f.face j) := by
  refine ⟨f.face_card j,f.face_sub j,?_⟩
  intro y hy
  constructor
  · intro eq
    exact Classical.byContradiction (fun hn => (f.lower j y hy hn).ne eq)
  · exact f.tight j y

theorem face_meet (i j : ι) : Fits (f.face i) (f.face j) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hi,hj⟩
  exact exposed_restrict (f.L j) (f.b j) (f.tight j)
    (fun z hz => f.lower j z (f.face_sub i hz)) hi hj

theorem face_cover (j : ι) (hx : x ∈ convexHull ℝ (vertices P : Set Space))
    (eq : f.L j x = f.b j) : x ∈ convexHull ℝ (f.face j : Set Space) := by
  let W := {z | f.L j z = f.b j}
  have m : x ∈ convexHull ℝ W := subset_convexHull ℝ _ eq
  have all : ∀ z ∈ (vertices P : Set Space), z ∉ W → f.L j z < f.b j := by
    intro z hz hn
    exact f.lower j z hz (fun h => hn (f.tight j z h))
  have cut := exposed_restrict (f.L j) (f.b j) (fun z h => h) all hx m
  refine convexHull_mono ?_ cut
  exact fun _ h => ((f.opening j).facet _ h.1).mp h.2

theorem surface {T : Set (Finset Space)} (u : ι)
    (members : ∀ X, X ∈ T ↔ ∃ i, i ≠ u ∧ f.face i = X) :
    SurfaceAway f.rows u T := by
  constructor
  · intro X hx
    obtain ⟨i,_,rfl⟩ := (members _).mp hx
    exact ⟨f.face_card i,f.face_sub i⟩
  · intro X hx
    obtain ⟨i,h,rfl⟩ := (members _).mp hx
    exact ⟨i,h,f.tight i,f.span i⟩
  · intro i ne x hx eq
    exact ⟨f.face i,(members _).mpr ⟨i,ne,rfl⟩,f.face_cover i hx eq⟩
  · intro X hx Y hy
    obtain ⟨i,_,rfl⟩ := (members _).mp hx
    obtain ⟨j,_,rfl⟩ := (members _).mp hy
    exact f.face_meet i j

end FacetRows

#print axioms FacetRows.rows
#print axioms FacetRows.surface

end PolytopeGeometry.MarkedFlip
