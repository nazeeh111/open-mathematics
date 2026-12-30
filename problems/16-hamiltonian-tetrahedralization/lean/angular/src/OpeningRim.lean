import OpeningChart
import PlaneSector

/-!
# The rim inequalities from extremality of the original vertices

A projected opening vertex cannot be between the other two. Every
projected old vertex lies in the projected opening triangle. These
two facts supply the whole sector restriction at a rim site.
-/
noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} {Q F : Finset Space} {R : HullRows Q ι} {u : ι}
    {p x y z : Space} {C : Chart R u}

theorem opening_away (s : Stacked p R u) (op : Opening R u F)
    (vertices : IsVertexSet Q) (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (xy : x ≠ y) (xz : x ≠ z) :
    loc C p x ∉ segment ℝ (loc C p y) (loc C p z) := by
  simp only [loc,opening_fixed s op hx,opening_fixed s op hy,opening_fixed s op hz]
  rintro ⟨α,β,ha,hb,one,eq⟩
  have tight (a : Space) (h : a ∈ F) : R.h u a = R.b u := (op.facet _ (op.sites h)).mpr h
  have on : R.h u (α • y + β • z) = R.b u := by
    rw [map_add,map_smul,map_smul,tight y hy,tight z hz,smul_eq_mul,smul_eq_mul,
      ← add_mul,one,one_mul]
  have original : α • y + β • z = x :=
    C.faithful on (tight _ hx) (by rw [map_add,map_smul,map_smul,eq])
  exact vertices.2 x (op.sites hx)
    (segment_subset_convexHull (show y ∈ (Q : Set Space) \ {x} from ⟨op.sites hy,xy.symm⟩)
      (show z ∈ (Q : Set Space) \ {x} from ⟨op.sites hz,xz.symm⟩)
      ⟨α,β,ha,hb,one,original⟩)

theorem opening_triple (op : Opening R u F) (hx : x ∈ F) :
    ∃ y z, F = {x,y,z} ∧ y ∈ F ∧ z ∈ F ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp op.three
  rcases Finset.mem_insert.mp hx with ax | rest
  · subst x
    exact ⟨b,c,rfl,by simp,by simp,ab,ac,bc⟩
  rcases Finset.mem_insert.mp rest with bx | cx
  · subst x
    exact ⟨a,c,Finset.insert_comm _ _ _,by simp,by simp,ab.symm,bc,ac⟩
  have cx' := Finset.mem_singleton.mp cx
  subst x
  exact ⟨a,b,by ext t; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto,
    by simp,by simp,ac.symm,bc.symm,ab⟩

theorem rim_sector (C : Chart R u) (s : Stacked p R u) (op : Opening R u F)
    (vertices : IsVertexSet Q) (hx : x ∈ F) {N : Finset Space} (sub : N ⊆ Q) :
    RimFan (loc C p x) (N.image (loc C p)) := by
  obtain ⟨y,z,enumerate,hy,hz,xy,xz,yz⟩ := opening_triple op hx
  have nonflat : area (loc C p x) (loc C p y) (loc C p z) ≠ 0 := by
    intro flat
    rcases between_three flat with here|here|here
    · exact opening_away s op vertices hx hy hz xy xz here
    · exact opening_away s op vertices hy hx hz xy.symm yz here
    · exact opening_away s op vertices hz hx hy xz.symm yz.symm here
  have all (a : Point) (ha : a ∈ N.image (loc C p)) :
      a ∈ convexHull ℝ ({loc C p x,loc C p y,loc C p z} : Set Point) := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    have mem := in_flat_opening C s op (sub hv)
    rw [enumerate] at mem
    simpa only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,
      Set.image_singleton] using mem
  rcases lt_or_gt_of_ne nonflat with neg|pos
  · have pos : 0 < area (loc C p x) (loc C p z) (loc C p y) := by
      rw [flip _ (loc C p y),neg_pos]
      exact neg
    refine ⟨_,_,pos,?_⟩
    intro q hq
    apply corner_sector pos
    rw [Set.pair_comm (loc C p z) (loc C p y)]
    exact all q hq
  exact ⟨_,_,pos,fun q hq => corner_sector pos (all q hq)⟩

#print axioms opening_away
#print axioms rim_sector
end PlaneCharge.Spatial
