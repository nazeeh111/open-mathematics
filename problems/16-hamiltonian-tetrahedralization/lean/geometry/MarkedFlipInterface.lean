import MarkedFlip
import FiveSiteBoundary

/-!
Persistence of the lateral interface. No hypothesis says that an
exterior cone avoids the changing diagonal. This is proved from the
original face-to-face condition, dimension and a common cone apex.

In a simultaneous replacement the new middle tetrahedron of a strict
move need not contain the apex. The last theorem uses the original
pair's entire region to transfer the exclusion to every new cell.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip
open FiveSite

def Fits (X Y : Finset Space) : Prop :=
  convexHull ℝ (X : Set Space) ∩ convexHull ℝ (Y : Set Space) =
  convexHull ℝ ((X : Set Space) ∩ (Y : Set Space))

theorem Fits.symm {X Y : Finset Space} (h : Fits X Y) : Fits Y X := by
  unfold Fits at *
  rw [Set.inter_comm, h, Set.inter_comm]

/-- An unchanged cell in the initial cone, distinct from both members
of the pair and meeting them face-to-face. -/
structure Exterior (P : Points) (X : Finset Space) : Prop where
  four : X.card = 4
  full : affineSpan ℝ (X : Set Space) = ⊤
  apex : P 0 ∈ X
  distinct : ∀ i, X ≠ original P i
  fits : ∀ i, Fits X (original P i)

variable {P Q : Points} {w u : Mass} {X : Finset Space} {n m : ℕ}
    {path : Fin n → Finset Space} {other : Fin m → Finset Space}

theorem Exchange.old_sub (f : Exchange P path) (i : Fin 2) :
    (original P i : Set Space) ⊆ range P := by
  rw [← coe_vertices]
  exact (f.old.tetra i).2.1

theorem Exchange.old_cover (f : Exchange P path) :
    (⋃ i, convexHull ℝ (original P i : Set Space)) = convexHull ℝ (range P) := by
  rw [f.old.covers, coe_vertices]

theorem Exchange.new_sub (f : Exchange P path) (j : Fin n) :
    (path j : Set Space) ⊆ range P := by
  rw [← coe_vertices]
  exact (f.new.tetra j).2.1

theorem old_miss (inj : Function.Injective P) (i : Fin 2) :
    P (oldOrder i) ∉ original P i := by
  rw [original_cells]
  exact fun h => (cell_mem inj).mp h rfl

theorem old_apex (P : Points) (i : Fin 2) : P 0 ∈ original P i := by
  fin_cases i <;> simp [original]

theorem shared (inj : Function.Injective P) :
    cell P 3 ∩ cell P 4 = {P 0, P 1, P 2} := by
  rw [cell, cell, ← Finset.image_inter _ _ inj, show
    Finset.univ.erase (3 : Site) ∩ Finset.univ.erase (4 : Site) = {0,1,2} by decide]
  simp

/-- A third tetrahedron of the original cone cannot contain both a
and b. Otherwise it would share the entire internal face pab. -/
theorem Exchange.no_third (f : Exchange P path) (ext : Exterior P X) :
    ¬ (P 1 ∈ X ∧ P 2 ∈ X) := by
  rintro ⟨ha,hb⟩
  obtain ⟨w,s,_⟩ := f.omissions
  let F := cell P 3 ∩ cell P 4
  have sub : F ⊆ X := by
    unfold F
    rw [shared s.inj]
    simp [Finset.insert_subset_iff, ext.apex, ha, hb]
  have omit3 : P 3 ∉ X := by
    intro h
    apply ext.distinct 0
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · change ({P 0,P 1,P 2,P 3} : Finset Space) ⊆ X
      simp [Finset.insert_subset_iff, ext.apex, ha, hb, h]
    · rw [ext.four, (f.old.tetra 0).1]
  have omit4 : P 4 ∉ X := by
    intro h
    apply ext.distinct 1
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · change ({P 0,P 1,P 2,P 4} : Finset Space) ⊆ X
      simp [Finset.insert_subset_iff, ext.apex, ha, hb, h]
    · rw [ext.four, (f.old.tetra 1).1]
  have base : ∀ i, 0 ≤ w i → P i ∈ (F : Set Space) := by
    intro i hi
    exact Finset.mem_inter.mpr ⟨(cell_mem s.inj).mpr (fun h => not_le_of_gt s.host (h ▸ hi)),
      (cell_mem s.inj).mpr (fun h => not_le_of_gt s.neighbor (h ▸ hi))⟩
  have touch : convexHull ℝ (X : Set Space) ∩ convexHull ℝ (range P) ⊆
      convexHull ℝ (F : Set Space) := by
    rintro x ⟨hx,hy⟩
    rw [← f.old_cover] at hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    have common : x ∈ convexHull ℝ ((X : Set Space) ∩ (original P i : Set Space)) := by
      rw [← ext.fits i]
      exact ⟨hx,hi⟩
    refine convexHull_mono ?_ common
    rintro y ⟨hyX,hyO⟩
    obtain ⟨j,rfl⟩ := f.old_sub i hyO
    exact Finset.mem_inter.mpr ⟨(cell_mem s.inj).mpr (fun h => omit3 (h ▸ hyX)),
      (cell_mem s.inj).mpr (fun h => omit4 (h ▸ hyX))⟩
  have small := s.toRelation.pinned ⟨0,s.apex⟩ ⟨3,s.host⟩ base
    (Finset.coe_subset.mpr sub) touch
  have h := (tetra_independent ext.four ext.full).card_le_card_of_subset_affineSpan small
  rw [ext.four, show F.card = 3 from cell_inter_card s.inj (by decide)] at h
  omega

/-- Any coefficient forced positive in a representation on a cell
forces incidence with every compatible face containing the point. -/
private theorem forced {i j k : Site} {x : Space} {S : Set Space}
    (r : FiveSite.Relation P w) (hi : 0 < w i) (hj : 0 < w j)
    (hu : Weights P x u) (ui : u i = 0) (uk : u k ≠ 0)
    (sub : S ⊆ range P) (miss : P j ∉ S) (hx : x ∈ convexHull ℝ S) : P k ∈ S := by
  obtain ⟨v,hv,sv⟩ := weights_of_mem sub hx
  have eq := r.rigid hi hj hu hv ui (sv j miss)
  subst v
  exact Classical.byContradiction fun h => uk (sv k h)

/-- Every point of the open diagonal ab is disjoint from every other
cone, including when ab lies strictly inside a nonsimplicial facet. -/
theorem Exchange.open_edge (f : Exchange P path) (ext : Exterior P X) :
    Disjoint (openSegment ℝ (P 1) (P 2)) (convexHull ℝ (X : Set Space)) := by
  obtain ⟨w,s,_⟩ := f.omissions
  rw [Set.disjoint_left]
  rintro x ⟨a,b,ha,hb,one,eq⟩ hx
  let u : Mass := ![0,a,b,0,0]
  have hu : Weights P x u := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [u, ha.le, hb.le]
    · simpa [u, Fin.sum_univ_succ] using one
    · simpa [u, Fin.sum_univ_succ] using eq
  have old : x ∈ convexHull ℝ (original P 0 : Set Space) := by
    apply hu.mem
    intro i hi
    fin_cases i <;> simp [u, original] at hi ⊢
  let S := (X : Set Space) ∩ (original P 0 : Set Space)
  have common : x ∈ convexHull ℝ S := by
    unfold S
    rw [← ext.fits 0]
    exact ⟨hx,old⟩
  have sub : S ⊆ range P := Set.inter_subset_right.trans (f.old_sub 0)
  have miss : P 4 ∉ S := fun h => old_miss s.inj 0 h.2
  have neg : 0 < (-w) 4 := neg_pos.mpr s.neighbor
  have hit (k) (nz : u k ≠ 0) : P k ∈ S :=
    forced s.toRelation.neg neg neg hu rfl nz sub miss common
  exact f.no_third ext ⟨(hit 1 ha.ne').1, (hit 2 hb.ne').1⟩

private theorem miss_side (s : Signed P w) (clear : ¬ (P 1 ∈ X ∧ P 2 ∈ X)) :
    ∃ i, 0 < w i ∧ P i ∉ X := by
  by_cases h : P 1 ∈ X
  · exact ⟨2, s.right, fun k => clear ⟨h,k⟩⟩
  · exact ⟨1, s.left, h⟩

/-- The cell X need not contain p. This is needed when two patches
are changed simultaneously. -/
theorem Exchange.fits_of_clear (f : Exchange P path) (fits : ∀ i, Fits X (original P i))
    (clear : ¬ (P 1 ∈ X ∧ P 2 ∈ X)) (j : Fin n) : Fits X (path j) := by
  obtain ⟨w,s,sites⟩ := f.omissions
  obtain ⟨i,hi,mi⟩ := miss_side s clear
  obtain ⟨k,hk,ek⟩ := sites j
  have mk : P k ∉ path j := by
    rw [ek]
    exact fun h => (cell_mem s.inj).mp h rfl
  refine Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx,hy⟩
  have inP := convexHull_mono (f.new_sub j) hy
  rw [← f.old_cover] at inP
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp inP
  let S := (X : Set Space) ∩ (original P a : Set Space)
  have common : x ∈ convexHull ℝ S := by
    unfold S
    rw [← fits a]
    exact ⟨hx,ha⟩
  have sub : S ⊆ range P := Set.inter_subset_right.trans (f.old_sub a)
  have cut := s.toRelation.meet hi hk sub (f.new_sub j) (fun h => mi h.1) mk
  have h : x ∈ convexHull ℝ (S ∩ (path j : Set Space)) := by
    rw [← cut]
    exact ⟨common,hy⟩
  refine convexHull_mono ?_ h
  exact fun _ hv => ⟨hv.1.1,hv.2⟩

/-- X cannot contain the new edge cd. Its midpoint would be on a
common face with one old cell, which omits one endpoint of cd. -/
theorem Exchange.no_new_edge (f : Exchange P path) (fits : ∀ i, Fits X (original P i))
    (clear : ¬ (P 1 ∈ X ∧ P 2 ∈ X)) : ¬ (P 3 ∈ X ∧ P 4 ∈ X) := by
  rintro ⟨hc,hd⟩
  obtain ⟨w,s,_⟩ := f.omissions
  obtain ⟨i,hi,mi⟩ := miss_side s clear
  let u : Mass := ![0,0,0,1/2,1/2]
  let x := (1/2 : ℝ) • P 3 + (1/2 : ℝ) • P 4
  have hu : Weights P x u := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> norm_num [u]
    · norm_num [u, Fin.sum_univ_succ]
    · simp [u, x, Fin.sum_univ_succ]
  have inX : x ∈ convexHull ℝ (X : Set Space) := by
    apply hu.mem
    intro k h
    fin_cases k <;> simp [u,hc,hd] at h ⊢
  have inP : x ∈ convexHull ℝ (range P) := hu.mem (fun k h => (h (Set.mem_range_self k)).elim)
  rw [← f.old_cover] at inP
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp inP
  let S := (X : Set Space) ∩ (original P a : Set Space)
  have common : x ∈ convexHull ℝ S := by
    unfold S
    rw [← fits a]
    exact ⟨inX,ha⟩
  have sub : S ⊆ range P := Set.inter_subset_right.trans (f.old_sub a)
  have ui : u i = 0 := by
    have n3 : i ≠ 3 := fun e => not_le_of_gt s.host (e ▸ hi.le)
    have n4 : i ≠ 4 := fun e => not_le_of_gt s.neighbor (e ▸ hi.le)
    fin_cases i <;> simp [u] at n3 n4 ⊢
  have nz : u (oldOrder a) ≠ 0 := by
    fin_cases a <;> change (1/2 : ℝ) ≠ 0 <;> norm_num
  have miss : P i ∉ S := fun h => mi h.1
  exact old_miss s.inj a (forced s.toRelation hi hi hu ui nz sub miss common).2

theorem Exchange.distinct_of_clear (f : Exchange P path) (fits : ∀ i, Fits X (original P i))
    (clear : ¬ (P 1 ∈ X ∧ P 2 ∈ X)) (j : Fin n) : X ≠ path j := by
  intro heq
  obtain ⟨w,s,sites⟩ := f.omissions
  obtain ⟨k,hk,eq⟩ := sites j
  apply f.no_new_edge fits clear
  rw [heq, eq]
  exact ⟨(cell_mem s.inj).mpr (fun e => not_le_of_gt s.host (e.symm ▸ hk.le)),
    (cell_mem s.inj).mpr (fun e => not_le_of_gt s.neighbor (e.symm ▸ hk.le))⟩

theorem Exchange.external (f : Exchange P path) (ext : Exterior P X) (j : Fin n) :
    Fits X (path j) ∧ X ≠ path j :=
  ⟨f.fits_of_clear ext.fits (f.no_third ext) j,
    f.distinct_of_clear ext.fits (f.no_third ext) j⟩

/-- New cells from disjoint pairs of the original cone remain distinct
and meet face-to-face. All separation hypotheses are on the old cells. -/
theorem Exchange.simultaneous (f : Exchange P path) (g : Exchange Q other)
    (apex : P 0 = Q 0) (ne : ∀ i j, original P i ≠ original Q j)
    (old : ∀ i j, Fits (original P i) (original Q j)) (i : Fin n) (j : Fin m) :
    Fits (path i) (other j) ∧ path i ≠ other j := by
  have outP (k : Fin 2) : Exterior P (original Q k) :=
    ⟨(g.old.tetra k).1, (g.old.tetra k).2.2, apex.symm ▸ old_apex Q k,
      fun a => (ne a k).symm, fun a => (old a k).symm⟩
  have outQ (k : Fin 2) : Exterior Q (original P k) :=
    ⟨(f.old.tetra k).1, (f.old.tetra k).2.2, apex ▸ old_apex P k, ne k, old k⟩
  have fits : ∀ k, Fits (path i) (original Q k) := fun k => (f.external (outP k) i).1.symm
  have clear : ¬ (Q 1 ∈ path i ∧ Q 2 ∈ path i) := by
    rintro ⟨ha,hb⟩
    let x := (1/2 : ℝ) • Q 1 + (1/2 : ℝ) • Q 2
    have edge : x ∈ openSegment ℝ (Q 1) (Q 2) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hx : x ∈ convexHull ℝ (path i : Set Space) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ha)
        (subset_convexHull ℝ _ hb) (openSegment_subset_segment _ _ _ edge)
    have region : x ∈ ⋃ k, convexHull ℝ (original P k : Set Space) := by
      rw [f.same_region]
      exact Set.mem_iUnion.mpr ⟨i,hx⟩
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp region
    exact Set.disjoint_left.mp (g.open_edge (outQ k)) edge hk
  exact ⟨g.fits_of_clear fits clear j, g.distinct_of_clear fits clear j⟩

end PolytopeGeometry.MarkedFlip
