import OpeningFaces

/-!
# Orientation, injectivity and the rim

These results use only the original hull rows, stacking, opening and
triangulated far surface. In particular the signs of the projected
triangles are consequences of the input data.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} {Q F U : Finset Space} {R : HullRows Q ι} {u : ι}
    {p x y a b z : Space} {C : Chart R u} {T : Set (Finset Space)}

theorem triple_sites (base : SurfaceAway R u T)
    (t : ({x,y,a} : Finset Space) ∈ T) :
    x ∈ Q ∧ y ∈ Q ∧ a ∈ Q ∧ x ≠ y ∧ x ≠ a ∧ y ≠ a := by
  obtain ⟨size,sub⟩ := base.triangles _ t
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff] at sub
  refine ⟨sub.1,sub.2.1,sub.2.2,?_,?_,?_⟩
  · intro eq; subst y
    rw [Finset.insert_idem] at size
    have n := Finset.card_le_two (a := x) (b := a)
    omega
  · intro eq; subst a
    rw [Finset.insert_comm x y,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at size
    have n := Finset.card_le_two (a := y) (b := x)
    omega
  · intro eq; subst a
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at size
    have n := Finset.card_le_two (a := x) (b := y)
    omega

variable [Fintype ι]

theorem vertex_in_face (base : SurfaceAway R u T) (op : Opening R u F)
    (vertices : IsVertexSet Q) (hx : x ∈ Q) : ∃ U ∈ T, x ∈ U := by
  obtain ⟨i,off,tight⟩ := op.far_vertex vertices hx
  obtain ⟨Y,hy,inside⟩ := base.cover i off _ (subset_convexHull ℝ _ hx) tight
  refine ⟨Y,hy,?_⟩
  by_contra no
  exact vertices.2 x hx (convexHull_mono (show (Y : Set Space) ⊆ (Q : Set Space) \ {x}
    from fun v hv => ⟨(base.triangles _ hy).2 hv, fun (e : v = x) => no (e ▸ hv)⟩) inside)

theorem injective (C : Chart R u) (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q) :
    InjOn (loc C p) (Q : Set Space) := by
  intro a ha b hb eq
  by_contra ne
  obtain ⟨X,hx,ax⟩ := vertex_in_face base op vertices ha
  obtain ⟨Y,hy,by'⟩ := vertex_in_face base op vertices hb
  have h := separate (C := C) s base hx hy (Finset.singleton_subset_iff.mpr ax)
    (Finset.singleton_subset_iff.mpr by') (by simp [ne])
  simp only [Finset.coe_singleton,Set.image_singleton,convexHull_singleton] at h
  exact Set.disjoint_left.mp h (show loc C p a ∈ ({loc C p a} : Set Point) from rfl) eq

theorem away (C : Chart R u) (s : Stacked p R u) (base : SurfaceAway R u T)
    (t : ({x,y,a} : Finset Space) ∈ T) :
    loc C p x ∉ segment ℝ (loc C p y) (loc C p a) := by
  obtain ⟨_,_,_,xy,xa,_⟩ := triple_sites base t
  have h := separate (C := C) s base t t (X := {x}) (Y := {y,a})
    (by simp) (by simp) (by simp [xy,xa])
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,
    convexHull_singleton,convexHull_pair] at h
  exact fun mem => Set.disjoint_left.mp h rfl mem

theorem triangle_area (C : Chart R u) (s : Stacked p R u) (base : SurfaceAway R u T)
    (t : ({x,y,a} : Finset Space) ∈ T) :
    area (loc C p x) (loc C p y) (loc C p a) ≠ 0 := by
  intro flat
  rcases between_three flat with h|h|h
  · exact away C s base t h
  · exact away C s base (x := y) (y := x) (a := a) (by rwa [Finset.insert_comm]) h
  · have eq : ({a,x,y} : Finset Space) = {x,y,a} := by
      ext v
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    exact away C s base (x := a) (y := x) (a := y) (eq.symm ▸ t) h

theorem opposite (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (ta : ({x,y,a} : Finset Space) ∈ T) (tb : ({x,y,b} : Finset Space) ∈ T)
    (ab : a ≠ b) (positive : 0 < area (loc C p x) (loc C p y) (loc C p a)) :
    0 < area (loc C p x) (loc C p b) (loc C p y) := by
  obtain ⟨hx,hy,ha,_,xa,ya⟩ := triple_sites base ta
  obtain ⟨_,_,hb,_,xb,yb⟩ := triple_sites base tb
  have inj := injective C s base op vertices
  have ax : loc C p a ≠ loc C p x := fun e => xa (inj hx ha e.symm)
  have ay : loc C p a ≠ loc C p y := fun e => ya (inj hy ha e.symm)
  have bx : loc C p b ≠ loc C p x := fun e => xb (inj hx hb e.symm)
  have by' : loc C p b ≠ loc C p y := fun e => yb (inj hy hb e.symm)
  have ab' : loc C p a ≠ loc C p b := fun e => ab (inj ha hb e)
  rw [flip _ (loc C p y),neg_pos]
  by_contra! bad
  have pos := lt_of_le_of_ne bad (Ne.symm (triangle_area C s base tb))
  rcases le_total 0 (area (loc C p x) (loc C p a) (loc C p b)) with f|f
  · exact clear s base tb ta (z := a) (by simp [Finset.insert_subset_iff]) pos ax ay ab' ⟨positive.le,f⟩
  · exact clear s base ta tb (z := b) (by simp [Finset.insert_subset_iff]) positive bx by' ab'.symm
      ⟨pos.le,by rw [flip _ (loc C p a)]; exact neg_nonneg.mpr f⟩

#print axioms injective
#print axioms triangle_area
#print axioms opposite
end PlaneCharge.Spatial
