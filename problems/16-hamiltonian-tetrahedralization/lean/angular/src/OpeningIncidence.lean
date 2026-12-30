import OpeningRim
import OpeningStrip

/-!
# From an actual far surface to the finite charge board

The input table records vertex names, old-side and triangular-face
labels, the two actual tips and the intermediate vertices of each old
side. All constraints in Labelled concern incidence or cardinality.
In particular there are no signed-area or sector hypotheses.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} {Q F : Finset Space} {R : HullRows Q ι} {u : ι}
    {p x y a b z : Space} {C : Chart R u} {T : Set (Finset Space)}

def nearby (Q : Finset Space) (T : Set (Finset Space)) (x : Space) : Finset Space :=
  Q.filter fun y => y ≠ x ∧ ∃ U ∈ T, ({x,y} : Finset Space) ⊆ U

theorem nearby_sub (Q : Finset Space) (T : Set (Finset Space)) (x : Space) :
    nearby Q T x ⊆ Q := Finset.filter_subset _ _

theorem neighbors (base : SurfaceAway R u T) (tri : ({x,y,a} : Finset Space) ∈ T) :
    y ∈ nearby Q T x ∧ a ∈ nearby Q T x := by
  obtain ⟨_,hy,ha,xy,xa,_⟩ := triple_sites base tri
  exact ⟨Finset.mem_filter.mpr ⟨hy,xy.symm,_,tri,by simp [Finset.insert_subset_iff]⟩,
    Finset.mem_filter.mpr ⟨ha,xa.symm,_,tri,by simp [Finset.insert_subset_iff]⟩⟩

structure Labels where
  point : Nat → Space
  pole : Nat → Bool → Space
  middle : Nat → List Space
  side : Nat → Space → Nat
  triangle : Finset Space → Nat

def Labels.old (M : Labels) (A : Layout) (i : Nat) (q : Bool) :=
  M.point (A.site i q)

def Labels.next (M : Labels) (A : Layout) (i : Nat) (q : Bool) :=
  if q then (M.middle i).getLastD (M.old A i false)
  else (M.middle i).headD (M.old A i true)

/-- These checks compare the old table with the actual triangles at
the two ends of every eligible side. Interior degree is read from the
set of actual neighboring vertices, including any new ones. -/
structure Labelled (A : Layout) (M : Labels) (Q F : Finset Space)
    (T : Set (Finset Space)) : Prop where
  band : ∀ i, A.eligible i = true →
    Band T (M.old A i false) (M.old A i true) (M.pole i false) (M.pole i true) (M.middle i)
  rim : ∀ j, A.rim j = true → M.point j ∈ F
  degree : ∀ i, A.eligible i = true → ∀ q, A.rim (A.site i q) = false →
    5 ≤ (nearby Q T (M.old A i q)).card
  identify : ∀ i, A.eligible i = true → ∀ q, M.side (A.site i q) (M.next A i q) = i
  identifyFace : ∀ i, A.eligible i = true → ∀ q r,
    ∃ t, A.face i t = M.triangle {M.old A i q,M.next A i q,M.pole i r}

/-- No inverse outside the carrier is ever read at an incidence. -/
def drawing (C : Chart R u) (p : Space) (T : Set (Finset Space)) (M : Labels)
    (A : Layout) : Scene where
  pos := fun x => loc C p (M.point x)
  fan := fun x => (nearby Q T (M.point x)).image (loc C p)
  chain := fun i => segmentStrip (loc C p) (M.old A i false) (M.old A i true)
    (M.pole i false) (M.pole i true) (M.middle i)
  sideTag := fun x t => M.side x (Function.invFunOn (loc C p) (Q : Set Space) t)
  faceTag := fun x t v => M.triangle {M.point x,Function.invFunOn (loc C p) (Q : Set Space) t,
    Function.invFunOn (loc C p) (Q : Set Space) v}

variable {M : Labels} {A : Layout} {i : Nat} {q : Bool}

theorem Labelled.incident (g : Labelled A M Q F T) (ok : A.eligible i = true)
    (q r : Bool) : ({M.old A i q,M.next A i q,M.pole i r} : Finset Space) ∈ T := by
  have h := g.band _ ok
  cases q <;> cases r
  · exact h.first.1
  · exact h.first.2
  · exact h.back.1
  · exact h.back.2

theorem origin (C : Chart R u) (p : Space) (T : Set (Finset Space))
    (M : Labels) (A : Layout) (i : Nat) (q : Bool) :
    ((drawing C p T M A).chain i).endAt q = loc C p (M.old A i q) := by
  cases q <;> rfl

theorem direction (C : Chart R u) (p : Space) (T : Set (Finset Space))
    (M : Labels) (A : Layout) (i : Nat) (q : Bool) :
    ((drawing C p T M A).ray i q).tip = loc C p (M.next A i q) := by
  cases q
  · exact List.headD_map
  · exact List.getLastD_map

theorem tips (C : Chart R u) (p : Space) (T : Set (Finset Space))
    (M : Labels) (A : Layout) (i : Nat) (q : Bool) :
    ∃ l r : Bool, ((drawing C p T M A).ray i q).left = loc C p (M.pole i l) ∧
      ((drawing C p T M A).ray i q).right = loc C p (M.pole i r) := by
  unfold Scene.ray drawing Strip.spoke segmentStrip
  dsimp only
  cases q <;> cases turnOver (loc C p) (M.old A i false) (M.old A i true)
      (M.pole i false) (M.middle i)
  · exact ⟨false,true,rfl,rfl⟩
  · exact ⟨true,false,rfl,rfl⟩
  · exact ⟨true,false,rfl,rfl⟩
  · exact ⟨false,true,rfl,rfl⟩

variable [Fintype ι]

theorem free_sector (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (tri : ({x,y,a} : Finset Space) ∈ T)
    (pos : 0 < area (loc C p x) (loc C p y) (loc C p a))
    (q : Point) (member : q ∈ (nearby Q T x).image (loc C p))
    (n₁ : q ≠ loc C p y) (n₂ : q ≠ loc C p a) :
    ¬ Sector (loc C p x) (loc C p y) (loc C p a) q := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp member
  obtain ⟨hs,ne,V,hv,edge⟩ := Finset.mem_filter.mp hz
  have nx : loc C p z ≠ loc C p x :=
    fun e => ne (injective C s base op vertices hs (triple_sites base tri).1 e)
  exact clear s base tri hv edge pos nx n₁ n₂

theorem Labelled.view (g : Labelled A M Q F T) (C : Chart R u) (s : Stacked p R u)
    (base : SurfaceAway R u T) (op : Opening R u F) (vertices : IsVertexSet Q)
    (ok : A.eligible i = true) (q : Bool) :
    View A (drawing C p T M A) i (A.site i q) q := by
  let D := drawing C p T M A
  obtain ⟨l,r,el,er⟩ := tips C p T M A i q
  have tl := g.incident ok q l
  have tr := g.incident ok q r
  have dir := direction C p T M A i q
  have inv := (injective C s base op vertices).leftInvOn_invFunOn
  have ti := triple_sites base tl
  have tj := triple_sites base tr
  have sign := Strip.end_side ((g.band i ok).valid C s base op vertices) q
  change Side ((D.chain i).endAt q) (D.ray i q).tip (D.ray i q).left (D.ray i q).right at sign
  have start : (D.chain i).endAt q = loc C p (M.old A i q) := origin C p T M A i q
  change (D.ray i q).tip = _ at dir
  change (D.ray i q).left = _ at el
  change (D.ray i q).right = _ at er
  rw [start,dir,el,er] at sign
  change View A D i (A.site i q) q
  constructor
  · exact start
  · rw [dir]; exact Finset.mem_image_of_mem _ (neighbors base tl).1
  · rw [el]; exact Finset.mem_image_of_mem _ (neighbors base tl).2
  · rw [er]; exact Finset.mem_image_of_mem _ (neighbors base tr).2
  · rw [dir,el]
    exact free_sector s base op vertices tl sign.left
  · rw [dir,er]
    have rev : ({M.old A i q,M.pole i r,M.next A i q} : Finset Space) ∈ T := by
      rw [Finset.pair_comm]; exact tr
    intro z hz nz nz'
    exact free_sector s base op vertices rev sign.right z hz nz' nz
  · rw [dir]
    change M.side _ (Function.invFunOn _ _ _) = _
    rw [inv ti.2.1]
    exact g.identify i ok q
  · rw [dir,el]
    change ∃ t, A.face i t = M.triangle {M.old A i q,Function.invFunOn _ _ _,Function.invFunOn _ _ _}
    rw [inv ti.2.1,inv ti.2.2.1]
    exact g.identifyFace i ok q l
  · rw [dir,er]
    change ∃ t, A.face i t = M.triangle {M.old A i q,Function.invFunOn _ _ _,Function.invFunOn _ _ _}
    rw [inv tj.2.1,inv tj.2.2.1,Finset.pair_comm]
    exact g.identifyFace i ok q r

theorem Labelled.straight (g : Labelled A M Q F T) (C : Chart R u) (s : Stacked p R u)
    (base : SurfaceAway R u T) (op : Opening R u F) (vertices : IsVertexSet Q) :
    Straight A (drawing C p T M A) := by
  constructor
  · intro j ok
    exact (g.band j ok).valid C s base op vertices
  · intro j ok t
    exact g.view C s base op vertices ok t
  · intro j on
    exact rim_sector C s op vertices (g.rim _ on) (nearby_sub _ _ _)
  · intro j ok t off
    change 5 ≤ ((nearby Q T (M.old A j t)).image (loc C p)).card
    have inj := injective C s base op vertices
    rw [Finset.card_image_of_injOn (fun _ hx _ hy =>
      inj (nearby_sub _ _ _ hx) (nearby_sub _ _ _ hy))]
    exact g.degree j ok t off

#print axioms free_sector
#print axioms Labelled.view
#print axioms Labelled.straight

end PlaneCharge.Spatial
