import OpeningSelection
import PlaneSpokes

/-!
# Change a real spoke at a site of degree at least five

At degree four the result alternatively returns an actual projected
alignment. The two incident faces of every spoke are supplied only
as a combinatorial incidence hypothesis. All orientation signs, crossing
tests and the geometric substitution are proved.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} {Q F : Finset Space} {R : HullRows Q ι} {u : ι}
    {p x y a b : Space} {T : Set (Finset Space)} {C : Chart R u}

def PairAt (T : Set (Finset Space)) (x y a b : Space) :=
  ({x,y,a} : Finset Space) ∈ T ∧ ({x,y,b} : Finset Space) ∈ T ∧ a ≠ b

def TwoFaces (Q : Finset Space) (T : Set (Finset Space)) (x : Space) :=
  ∀ y ∈ nearby Q T x, ∃ a b, PairAt T x y a b

def SpokeChange (P : Space → Space) (p : Space) (T : Set (Finset Space)) (x : Space) :=
  ∃ y a b, PairAt T x y a b ∧ CrossIn P {x,y,a} {x,y,b} ∧ Replacement p x y a b

def Alignment (P : Space → Space) (T : Set (Finset Space)) (x : Space) :=
  ∃ y a b, PairAt T x y a b ∧ P x ∈ openSegment ℝ (P a) (P b)

def Tagged (T : Set (Finset Space)) (P : Space → Point) (x : Space) (sp : Spoke) :=
  ∃ y a b, PairAt T x y a b ∧ sp = ⟨P y,P a,P b⟩

variable [Fintype ι]

theorem PairAt.star (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (pair : PairAt T x y a b)
    (pos : 0 < area (loc C p x) (loc C p y) (loc C p a)) :
    Star (loc C p x) ((nearby Q T x).image (loc C p)) ⟨loc C p y,loc C p a,loc C p b⟩ := by
  have neg := opposite s base op vertices pair.1 pair.2.1 pair.2.2 pos
  have rev : ({x,b,y} : Finset Space) ∈ T := by
    rw [Finset.pair_comm]; exact pair.2.1
  refine ⟨⟨pos,neg⟩,Finset.mem_image_of_mem _ (neighbors base pair.1).1,
    Finset.mem_image_of_mem _ (neighbors base pair.1).2,
    Finset.mem_image_of_mem _ (neighbors base pair.2.1).2,
    free_sector s base op vertices pair.1 pos,?_⟩
  exact fun z hz ny nb => free_sector s base op vertices rev neg z hz nb ny

theorem TwoFaces.tagged (C : Chart R u) (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (two : TwoFaces Q T x) (r : Point) (member : r ∈ (nearby Q T x).image (loc C p)) :
    ∃ sp, sp.tip = r ∧ Star (loc C p x) ((nearby Q T x).image (loc C p)) sp ∧
      Tagged T (loc C p) x sp := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp member
  obtain ⟨u',v,pair⟩ := two _ hz
  rcases lt_or_gt_of_ne (triangle_area C s base pair.1) with neg | pos
  · have pos' : 0 < area (loc C p x) (loc C p u') (loc C p z) := by
      rwa [flip _ (loc C p z),neg_pos]
    have left : ({z,x,u'} : Finset Space) ∈ T := by rw [Finset.insert_comm]; exact pair.1
    have right : ({z,x,v} : Finset Space) ∈ T := by rw [Finset.insert_comm]; exact pair.2.1
    have prior : 0 < area (loc C p z) (loc C p x) (loc C p u') := by
      rw [cyclic (loc C p u'),cyclic (loc C p x)]
      exact pos'
    have good := opposite s base op vertices left right pair.2.2 prior
    rw [cyclic (loc C p x)] at good
    have newPair : PairAt T x z v u' := ⟨pair.2.1,pair.1,pair.2.2.symm⟩
    exact ⟨_,rfl,newPair.star s base op vertices good,z,v,u',newPair,rfl⟩
  exact ⟨_,rfl,pair.star s base op vertices pos,z,u',v,pair,rfl⟩

theorem free_or_aligned (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q) (two : TwoFaces Q T x)
    (four : 4 ≤ (nearby Q T x).card) :
    SpokeChange (Stacked.project p R u) p T x ∨
      ((nearby Q T x).card = 4 ∧ Alignment (Stacked.project p R u) T x) := by
  obtain ⟨C⟩ := exists_chart s
  let N := (nearby Q T x).image (loc C p)
  have inj := injective C s base op vertices
  have same : N.card = (nearby Q T x).card :=
    Finset.card_image_of_injOn (fun _ hx _ hy =>
      inj (nearby_sub _ _ _ hx) (nearby_sub _ _ _ hy))
  by_cases exceptional : (nearby Q T x).card = 4 ∧ Alignment (Stacked.project p R u) T x
  · exact Or.inr exceptional
  have ok (sp : Spoke) (_ : Star (loc C p x) N sp) (tag : Tagged T (loc C p) x sp) :
      5 ≤ N.card ∨ loc C p x ∉ openSegment ℝ sp.left sp.right := by
    by_cases large : 5 ≤ N.card
    · exact .inl large
    obtain ⟨z,u',v,pair,rfl⟩ := tag
    obtain ⟨hx,_,hu,_⟩ := triple_sites base pair.1
    have hv := (triple_sites base pair.2.1).2.2.1
    exact Or.inr (fun hit => exceptional ⟨by omega,z,u',v,pair,(aligned_iff C s hx hu hv).mp hit⟩)
  obtain ⟨sp,_,⟨z,u',v,pair,rfl⟩,cross⟩ :=
    free_spoke (Tagged T (loc C p) x) (N := N) (x := loc C p x)
      (by omega) (two.tagged C s base op vertices) ok
  obtain ⟨hx,hz,hu,_⟩ := triple_sites base pair.1
  have hv := (triple_sites base pair.2.1).2.2.1
  have good := (cross_iff C s hx hz hu hv).mp cross
  exact Or.inl ⟨z,u',v,pair,⟨x,z,u',v,rfl,rfl,good⟩,exchange s base pair.1 pair.2.1 good⟩

theorem growing (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q) (two : TwoFaces Q T x)
    (five : 5 ≤ (nearby Q T x).card) :
    SpokeChange (Stacked.project p R u) p T x := by
  rcases free_or_aligned s base op vertices two (by omega) with yes|⟨small,_⟩
  · exact yes
  omega

#print axioms free_or_aligned
#print axioms growing
end PlaneCharge.Spatial
