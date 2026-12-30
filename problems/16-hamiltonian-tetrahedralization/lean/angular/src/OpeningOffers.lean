import OpeningIncidence
import PlaneDensity

/-!
# Returning to the spatial tests in the original charge argument

Usable is written solely with the original projection, physical vertices
and actual triangles. It names a crossing or an aligned intermediate site,
or an explicitly flagged proper expansion in the two exceptional boards.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} {Q F : Finset Space} {R : HullRows Q ι} {u : ι}
    {p x y a b z : Space} {C : Chart R u} {T : Set (Finset Space)} {zs : List Space}

def Route (P : Space → Space) (x y a b : Space) (zs : List Space) : Prop :=
  (∃ v ∈ Bases x zs y,
    (openSegment ℝ (P v.1) (P v.2) ∩ openSegment ℝ (P a) (P b)).Nonempty) ∨
    ∃ t ∈ zs, P t ∈ openSegment ℝ (P a) (P b)

theorem Route.cross_or_alignment {P : Space → Space} (route : Route P x y a b zs) :
    (∃ v ∈ Bases x zs y,
      CrossIn P {v.1,v.2,a} {v.1,v.2,b}) ∨
    ∃ t ∈ zs, P t ∈ openSegment ℝ (P a) (P b) := by
  rcases route with ⟨v,hv,e⟩|align
  · exact Or.inl ⟨v,hv,v.1,v.2,a,b,rfl,rfl,e⟩
  exact Or.inr align

theorem Route.single {P : Space → Space} (route : Route P x y a b []) :
    CrossIn P {x,y,a} {x,y,b} := by
  rcases route.cross_or_alignment with ⟨v,hv,e⟩ | ⟨_,mem,_⟩
  · have eq : v = (x,y) := List.mem_singleton.mp hv
    subst v
    exact e
  cases mem

theorem aligned_iff (C : Chart R u) (s : Stacked p R u)
    (hz : z ∈ Q) (ha : a ∈ Q) (hb : b ∈ Q) :
    loc C p z ∈ openSegment ℝ (loc C p a) (loc C p b) ↔
    Stacked.project p R u z ∈ openSegment ℝ (Stacked.project p R u a) (Stacked.project p R u b) := by
  constructor
  · rintro ⟨r,t,hr,ht,one,e⟩
    refine ⟨r,t,hr,ht,one,?_⟩
    have plane : R.h u (r • Stacked.project p R u a + t • Stacked.project p R u b) = R.b u := by
      rw [map_add,map_smul,map_smul,(s.projection ha).2,(s.projection hb).2,
        smul_eq_mul,smul_eq_mul,← add_mul,one,one_mul]
    exact C.faithful plane (s.projection hz).2 (by rw [map_add,map_smul,map_smul]; exact e)
  · rintro ⟨r,t,hr,ht,one,e⟩
    exact ⟨r,t,hr,ht,one,by simpa only [loc,map_add,map_smul] using congrArg C.read e⟩

theorem move_swap (x y a b : Point) (zs : List Point) :
    Movable b a x zs y ↔ Movable a b x zs y := by
  simp only [Movable,Cross,openSegment_symm ℝ b a]

theorem Band.route (C : Chart R u) (s : Stacked p R u) (base : SurfaceAway R u T)
    (h : Band T x y a b zs) :
    (segmentStrip (loc C p) x y a b zs).CanChange ↔
      Route (Stacked.project p R u) x y a b zs := by
  have swap : (segmentStrip (loc C p) x y a b zs).CanChange ↔
      Movable (loc C p a) (loc C p b) (loc C p x) (zs.map (loc C p)) (loc C p y) := by
    unfold segmentStrip Strip.CanChange
    dsimp only
    cases turnOver (loc C p) x y a zs
    · exact Iff.rfl
    · exact move_swap _ _ _ _ _
  rw [swap,Movable,map_bases,Route]
  have ha := (triple_sites base h.first.1).2.2.1
  have hb := (triple_sites base h.first.2).2.2.1
  constructor
  · rintro (⟨v,hv,hit⟩ | ⟨t,ht,on⟩)
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      obtain ⟨hf,hs,_⟩ := triple_sites base (h.faces w hw).1
      exact Or.inl ⟨w,hw,(cross_iff C s hf hs ha hb).mp hit⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
      exact Or.inr ⟨w,hw,(aligned_iff C s (h.intermediate base hw) ha hb).mp on⟩
  · rintro (⟨w,hw,hit⟩ | ⟨w,hw,on⟩)
    · obtain ⟨hf,hs,_⟩ := triple_sites base (h.faces w hw).1
      exact Or.inl ⟨_,List.mem_map.mpr ⟨w,hw,rfl⟩,(cross_iff C s hf hs ha hb).mpr hit⟩
    exact Or.inr ⟨_,List.mem_map.mpr ⟨w,hw,rfl⟩,(aligned_iff C s (h.intermediate base hw) ha hb).mpr on⟩

def Usable (P : Space → Space) (A : Layout) (M : Labels) (i : Nat) :=
  A.eligible i = true ∧
    (Route P (M.old A i false) (M.old A i true) (M.pole i false) (M.pole i true)
      (M.middle i) ∨
     (A.special i = true ∧ M.middle i ≠ []))

variable {M : Labels} {A : Layout} {i : Nat}

theorem Labelled.usable (g : Labelled A M Q F T) (s : Stacked p R u)
    (base : SurfaceAway R u T) (eligible : A.eligible i = true)
    (yes : Offered A (drawing C p T M A) i) : Usable (Stacked.project p R u) A M i := by
  refine ⟨eligible,?_⟩
  rcases yes with move|⟨special,proper⟩
  · exact Or.inl (((g.band _ eligible).route C s base).mp move)
  refine Or.inr ⟨special,?_⟩
  intro empty
  apply proper
  change (M.middle i).map _ = _
  rw [empty,List.map_nil]

theorem Labelled.ordinary {B : ThreeTurnCharges.Board}
    (g : Labelled (Ordinary.layout B) M Q F T) (s : Stacked p R u)
    (base : SurfaceAway R u T)
    (ok : Ordinary.Usable B (drawing C p T M (Ordinary.layout B)) i) :
    Usable (Stacked.project p R u) (Ordinary.layout B) M i :=
  g.usable (C := C) s base ok.1 (.inl ok.2)

theorem Labelled.interior {B : InteriorCharges.Board}
    (g : Labelled (Interior.layout B) M Q F T) (s : Stacked p R u)
    (base : SurfaceAway R u T)
    (ok : Interior.Usable B (drawing C p T M (Interior.layout B)) i) :
    Usable (Stacked.project p R u) (Interior.layout B) M i :=
  g.usable (C := C) s base ok.1 ok.2

/-- A geometric expansion uses the recorded pair of old pole sites
in either order. No condition on them is needed for an unexpanded side. -/
def PoleIncidence (B : InteriorCharges.Board) (M : Labels) :=
  ∀ i, B.eligible i = true → InteriorCharges.bit B.fixed i = false →
    M.middle i ≠ [] → ∀ q,
      M.pole i q = M.point (InteriorCharges.byte B.poles (2*i)) ∨
      M.pole i q = M.point (InteriorCharges.byte B.poles (2*i+1))

theorem PoleIncidence.project {B : InteriorCharges.Board}
    (labels : PoleIncidence B M) (C : Chart R u) (p : Space) (T : Set (Finset Space)) :
    Interior.PoleLabels B (drawing C p T M (Interior.layout B)) := by
  intro j ok unfixed expanded
  have live : M.middle j ≠ [] := by
    intro empty
    apply expanded
    change (M.middle j).map _ = _
    rw [empty,List.map_nil]
  have poles (q : Bool) :
      Interior.RecordedPole B (drawing C p T M (Interior.layout B)) j (loc C p (M.pole j q)) := by
    rcases labels j ok unfixed live q with e|e
    · exact .inl (congrArg (loc C p) e)
    · exact .inr (congrArg (loc C p) e)
  unfold drawing segmentStrip
  dsimp only
  cases turnOver (loc C p) (M.old (Interior.layout B) j false)
    (M.old (Interior.layout B) j true) (M.pole j false) (M.middle j)
  · exact ⟨poles false,poles true⟩
  · exact ⟨poles true,poles false⟩

#print axioms Band.route
#print axioms Labelled.usable
#print axioms PoleIncidence.project

end PlaneCharge.Spatial
