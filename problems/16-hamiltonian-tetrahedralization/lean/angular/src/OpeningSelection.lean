import OpeningOffers
import MarkedFlipBlocks

/-!
# Selections on the actual unmodified vertices

A certified choice now contains the original open-diagonal witness and a
full spatial Exchange on that column, or a projected alignment, or an
explicitly flagged expansion. The latter two alternatives are identified
only. Each available side is tested at the same apex and opening.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} {Q F : Finset Space} {R : HullRows Q ι} {u : ι}
    {p x y a b z : Space} {T : Set (Finset Space)} {zs : List Space}
    {A : Layout} {M : Labels} {i : Nat}

def Replacement (p x y a b : Space) :=
  Exchange (points p x y a b) (around (points p x y a b)) ∨
  Exchange (points p x y a b) (switched (points p x y a b))

/-- An ordinary side gives a geometric substitution. The two other
alternatives are explicitly distinguished in the result. -/
def Witness (P : Space → Space) (p : Space) (A : Layout) (M : Labels) (i : Nat) :=
  let x := M.old A i false
  let y := M.old A i true
  let a := M.pole i false
  let b := M.pole i true
  A.eligible i = true ∧ (
    (∃ v ∈ Bases x (M.middle i) y,
      (openSegment ℝ (P v.1) (P v.2) ∩ openSegment ℝ (P a) (P b)).Nonempty ∧
      Replacement p v.1 v.2 a b) ∨
    (∃ t ∈ M.middle i, P t ∈ openSegment ℝ (P a) (P b)) ∨
    (A.special i = true ∧ M.middle i ≠ []))

theorem Witness.plain {P : Space → Space} (h : Witness P p A M i)
    (one : M.middle i = []) :
    let x := M.old A i false
    let y := M.old A i true
    let a := M.pole i false
    let b := M.pole i true
    CrossIn P {x,y,a} {x,y,b} ∧ Replacement p x y a b := by
  simp only [Witness,one,Bases,List.mem_singleton,List.not_mem_nil,false_and,
    exists_false,ne_eq,not_true_eq_false,and_false,or_false,exists_eq_left] at h
  exact ⟨⟨_,_,_,_,rfl,rfl,h.2.1⟩,h.2.2⟩

variable [Fintype ι]

theorem exchange (s : Stacked p R u) (base : SurfaceAway R u T)
    (hx : ({x,y,a} : Finset Space) ∈ T) (hy : ({x,y,b} : Finset Space) ∈ T)
    (cross : (openSegment ℝ (Stacked.project p R u x) (Stacked.project p R u y) ∩
      openSegment ℝ (Stacked.project p R u a) (Stacked.project p R u b)).Nonempty) :
    Replacement p x y a b := by
  obtain ⟨vx,vy,va,_⟩ := triple_sites base hx
  have vb := (triple_sites base hy).2.2.1
  obtain ⟨r,hr,_,ex⟩ := (s.projection vx).1
  obtain ⟨t,ht,_,ey⟩ := (s.projection vy).1
  obtain ⟨m,hm,_,ea⟩ := (s.projection va).1
  obtain ⟨n,hn,_,eb⟩ := (s.projection vb).1
  rw [ex,ey,ea,eb] at cross
  have test : ProjectedCross p x y a b := ⟨r,t,m,n,hr,ht,hm,hn,cross⟩
  have mesh := (s.far base ⟨_,hx⟩).cones
  obtain ⟨len,cells,exch⟩ := mesh.exchange (a := x) (b := y) (c := a) (d := b)
    ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩ test
  rcases exch.order (p := p) rfl with ⟨ok,_⟩|⟨ok,_⟩
  · exact Or.inl ok
  · exact Or.inr ok

theorem Labelled.witness (g : Labelled A M Q F T) (s : Stacked p R u)
    (base : SurfaceAway R u T) (ok : Usable (Stacked.project p R u) A M i) :
    Witness (Stacked.project p R u) p A M i := by
  refine ⟨ok.1,?_⟩
  rcases ok.2 with (⟨v,hv,e⟩ | align) | proper
  · obtain ⟨tri,other⟩ := (g.band _ ok.1).faces v hv
    exact Or.inl ⟨v,hv,e,exchange s base tri other e⟩
  · exact Or.inr (Or.inl align)
  · exact Or.inr (Or.inr proper)

def Outside (B : ThreeTurnCharges.Board) (rows : ThreeTurnCharges.Table)
    (M : Labels) (P : Space → Space) (p : Space) :=
  ∃ row ∈ rows, Witness P p (Ordinary.layout B) M row.1 ∧
    Witness P p (Ordinary.layout B) M row.2

def Inside (B : InteriorCharges.Board) (rows : Nat)
    (M : Labels) (P : Space → Space) (p : Space) :=
  ∃ i j, InteriorCharges.row B rows i j = true ∧
    Witness P p (Interior.layout B) M i ∧ Witness P p (Interior.layout B) M j

theorem ordinary {B : ThreeTurnCharges.Board} {rows : ThreeTurnCharges.Table}
    (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Ordinary.layout B) M Q F T)
    (proved : ∀ D : Scene, Straight (Ordinary.layout B) D →
      ∃ r ∈ rows, Ordinary.Usable B D r.1 ∧ Ordinary.Usable B D r.2) :
    Outside B rows M (Stacked.project p R u) p := by
  obtain ⟨C⟩ := exists_chart s
  obtain ⟨r,mem,a',b'⟩ := proved _ (g.straight C s base op vertices)
  exact ⟨r,mem,g.witness s base (g.ordinary s base a'),g.witness s base (g.ordinary s base b')⟩

theorem interior {B : InteriorCharges.Board} {rows : Nat}
    (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout B) M Q F T)
    (poles : B.groups ≠ [] → PoleIncidence B M)
    (proved : ∀ D : Scene, Straight (Interior.layout B) D →
      (B.groups ≠ [] → Interior.PoleLabels B D) → Interior.Selection B rows D) :
    Inside B rows M (Stacked.project p R u) p := by
  obtain ⟨C⟩ := exists_chart s
  obtain ⟨i,j,mem,a',b'⟩ := proved _ (g.straight C s base op vertices)
    (fun ne => (poles ne).project C p T)
  exact ⟨i,j,mem,g.witness s base (g.interior s base a'),g.witness s base (g.interior s base b')⟩

theorem individual {B : InteriorCharges.Board} {U : InteriorCharges.Pool}
    (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout B) M Q F T)
    (proved : ∀ D : Scene, Straight (Interior.layout B) D →
      ∃ j, U j = true ∧ Interior.Usable B D j) :
    ∃ j, U j = true ∧ Witness (Stacked.project p R u) p (Interior.layout B) M j := by
  obtain ⟨C⟩ := exists_chart s
  obtain ⟨j,mem,a'⟩ := proved _ (g.straight C s base op vertices)
  exact ⟨j,mem,g.witness s base (g.interior s base a')⟩

/-- A verified ordinary trace needs only physical hypotheses and
incidence. No chart, drawing, free bits or assignment are supplied. -/
theorem ordinary_trace {B : ThreeTurnCharges.Board} {rows : ThreeTurnCharges.Table}
    (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Ordinary.layout B) M Q F T) (proof : ThreeTurnCharges.Trace)
    (ok : ThreeTurnCharges.check B rows (ThreeTurnCharges.seed rows) proof = true) :
    Outside B rows M (Stacked.project p R u) p :=
  ordinary s base op vertices g (fun _ h => Ordinary.selection h proof ok)

theorem interior_trace {B : InteriorCharges.Board} {rows : Nat}
    (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout B) M Q F T)
    (poles : B.groups ≠ [] → PoleIncidence B M)
    (proof : InteriorCharges.Trace)
    (ok : InteriorCharges.check B rows (InteriorCharges.seed B rows) proof = true) :
    Inside B rows M (Stacked.project p R u) p :=
  interior s base op vertices g poles (fun _ h tags => Interior.selection h tags proof ok)

#print axioms Witness.plain
#print axioms exchange
#print axioms Labelled.witness
#print axioms ordinary_trace
#print axioms interior_trace
#print axioms individual
end PlaneCharge.Spatial
