import OpeningChart
import PlaneSector

/-!
# Empty angular sectors from the original far triangles

All references to triangles here are to the unprojected finite vertex
sets on the surface. Restrictions to faces are justified using affine
independence of the original cones. The sector test is derived.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} {Q F X Y U V : Finset Space} {R : HullRows Q ι} {u : ι}
    {p x y a b z : Space} {C : Chart R u} {T : Set (Finset Space)}

private theorem restrict_to_face {S X Y : Finset Space}
    (rank : AffineIndependent ℝ ((↑) : S → Space)) (sub : X ⊆ S)
    (hx : z ∈ convexHull ℝ (X : Set Space))
    (hint : z ∈ convexHull ℝ ((S : Set Space) ∩ (Y : Set Space))) :
    z ∈ convexHull ℝ ((X : Set Space) ∩ (Y : Set Space)) := by
  have index : (X : Set Space) ∩ (Y : Set Space) =
      (X : Set Space) ∩ (↑(S ∩ Y) : Set Space) := by
    rw [Finset.coe_inter]
    ext r
    simp only [Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [index,rank.convexHull_inter sub Finset.inter_subset_left,Finset.coe_inter]
  exact ⟨hx,hint⟩

theorem face_fit [Fintype ι] (s : Stacked p R u) (base : SurfaceAway R u T)
    (hu : U ∈ T) (hv : V ∈ T) (xu : X ⊆ U) (yv : Y ⊆ V) :
    Fits (insert p X) (insert p Y) := by
  have far := s.far base ⟨U,hu⟩
  have rank (S : Finset Space) (hs : S ∈ T) :
      AffineIndependent ℝ ((↑) : ↑(insert p S : Finset Space) → Space) := by
    obtain ⟨four,_,full,_⟩ := far.cones.tetra _ ⟨S,hs,rfl⟩
    exact FiveSite.tetra_independent four full
  have left := Finset.insert_subset_insert p xu
  have right := Finset.insert_subset_insert p yv
  refine Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_mono Set.inter_subset_right))
  rintro r ⟨hx,hy⟩
  have both : r ∈ convexHull ℝ ((↑(insert p U) : Set Space) ∩ (↑(insert p V) : Set Space)) := by
    rw [← far.cone_meet hu hv]
    exact ⟨convexHull_mono (Finset.coe_subset.mpr left) hx,
      convexHull_mono (Finset.coe_subset.mpr right) hy⟩
  have part := restrict_to_face (rank _ hu) left hx both
  rw [Set.inter_comm] at part ⊢
  exact restrict_to_face (rank _ hv) right hy part

/-- A common point of two projected subfaces lifts to the cone over just
their shared vertices. -/
theorem common_lift [Fintype ι] (s : Stacked p R u) (base : SurfaceAway R u T)
    (hu : U ∈ T) (hv : V ∈ T) (xu : X ⊆ U) (yv : Y ⊆ V)
    {r : Point} (left : r ∈ convexHull ℝ (loc C p '' (X : Set Space)))
    (right : r ∈ convexHull ℝ (loc C p '' (Y : Set Space))) :
    ∃ w : Space, w ∈ convexHull ℝ (insert p ((X : Set Space) ∩ (Y : Set Space))) ∧
      R.h u w = R.b u ∧ C.read w = r := by
  obtain ⟨w,hw,tw,rfl⟩ := lift_point s (xu.trans (base.triangles U hu).2) left
  obtain ⟨v,hh,tv,eq⟩ := lift_point s (yv.trans (base.triangles V hv).2) right
  have same := C.faithful (show v ∈ {t | R.h u t = R.b u} from tv)
    (show w ∈ {t | R.h u t = R.b u} from tw) eq
  subst v
  have sets : insert p ((X : Set Space) ∩ (Y : Set Space)) =
      (↑(insert p X) : Set Space) ∩ (↑(insert p Y) : Set Space) := by
    ext t
    simp only [Finset.coe_insert,Set.mem_insert_iff,Set.mem_inter_iff]
    tauto
  refine ⟨w,?_,tw,rfl⟩
  rw [sets,← face_fit s base hu hv xu yv]
  exact ⟨hw,hh⟩

theorem separate [Fintype ι] (s : Stacked p R u) (base : SurfaceAway R u T)
    (hu : U ∈ T) (hv : V ∈ T) (xu : X ⊆ U) (yv : Y ⊆ V)
    (dis : Disjoint (X : Set Space) (Y : Set Space)) :
    Disjoint (convexHull ℝ (loc C p '' (X : Set Space)))
      (convexHull ℝ (loc C p '' (Y : Set Space))) := by
  apply Set.disjoint_left.mpr
  intro r left right
  obtain ⟨w,hw,tw,_⟩ := common_lift s base hu hv xu yv left right
  rw [Set.disjoint_iff_inter_eq_empty.mp dis, show insert p (∅ : Set Space) = {p} by ext t; simp, convexHull_singleton] at hw
  have e : w = p := hw
  subst w
  exact s.beyond.ne tw.symm

/-- Even a third edge along the boundary of a projected sector is impossible.
The two actual triangles may belong to the same planar facet of Q. -/
theorem clear [Fintype ι] (s : Stacked p R u) (base : SurfaceAway R u T)
    (tri : ({x,a,b} : Finset Space) ∈ T) (hv : V ∈ T)
    (edge : ({x,z} : Finset Space) ⊆ V)
    (positive : 0 < area (loc C p x) (loc C p a) (loc C p b))
    (nx : loc C p z ≠ loc C p x) (na : loc C p z ≠ loc C p a)
    (nb : loc C p z ≠ loc C p b) : ¬ Sector (loc C p x) (loc C p a) (loc C p b) (loc C p z) := by
  intro inside
  obtain ⟨r,hr,inTri,diff⟩ := Sector.meet positive inside nx
  have left : r ∈ convexHull ℝ (loc C p '' (↑({x,a,b} : Finset Space) : Set Space)) := by
    simpa only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,
      Set.image_singleton] using inTri
  have right : r ∈ convexHull ℝ (loc C p '' (↑({x,z} : Finset Space) : Set Space)) := by
    simpa only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,
      convexHull_pair] using hr
  obtain ⟨w,mem,tight,hit⟩ := common_lift s base tri hv (Finset.Subset.refl _) edge left right
  have eq : (↑({x,a,b} : Finset Space) : Set Space) ∩
      (↑({x,z} : Finset Space) : Set Space) = {x} := by
    have za : z ≠ a := fun h => na (congrArg _ h)
    have zb : z ≠ b := fun h => nb (congrArg _ h)
    have zx : z ≠ x := fun h => nx (congrArg _ h)
    ext t
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_inter_iff,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨f,h|h⟩
      · exact h
      · subst t
        exact f.resolve_right (fun g => g.elim za zb)
    · exact fun h => ⟨.inl h,.inl h⟩
  rw [eq,convexHull_pair] at mem
  have hx : x ∈ Q := (base.triangles _ tri).2 (Finset.mem_insert_self _ _)
  exact diff (hit.symm.trans (congrArg C.read (unique_cut s hx mem tight)))

#print axioms face_fit
#print axioms common_lift
#print axioms separate
#print axioms clear
end PlaneCharge.Spatial
