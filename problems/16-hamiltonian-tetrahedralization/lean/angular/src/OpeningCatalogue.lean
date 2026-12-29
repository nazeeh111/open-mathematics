import PlaneCatalogue
import OpeningSelection
import OpeningCount
import OpeningSpokes

/-!
# Applying any of the 444 compiled declarations in real three-space

Use the spatial corollary matching the conclusion of the catalogue entry.
The only two extra pole tables are handled explicitly at the end.
Every result is conditional on the actual input and its incidence labels,
with no angular assumption and no chosen planar chart.
-/

noncomputable section
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
open PlaneCharge.Spatial
namespace PlaneCharge.Catalogue

variable {ι : Type} [Fintype ι] {Q F : Finset Space} {R : HullRows Q ι} {u : ι}
    {p : Space} {T : Set (Finset Space)} {M : Labels}

theorem Outside.spatial {B : ThreeTurnCharges.Board} {rows : ThreeTurnCharges.Table}
    (verified : Outside B rows) (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Ordinary.layout B) M Q F T) :
    Spatial.Outside B rows M (Stacked.project p R u) p :=
  ordinary s base op vertices g verified

theorem Inside.spatial {B : InteriorCharges.Board} {rows : Nat}
    (verified : Inside B rows) (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout B) M Q F T) :
    Spatial.Inside B rows M (Stacked.project p R u) p := by
  obtain ⟨C⟩ := exists_chart s
  obtain ⟨i,j,mem,a,b⟩ := verified _ (g.straight C s base op vertices)
  exact ⟨i,j,mem,g.witness s base (g.interior s base a),g.witness s base (g.interior s base b)⟩

theorem WithPoles.spatial {B : InteriorCharges.Board} {rows : Nat}
    (verified : WithPoles B rows) (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout B) M Q F T) (poles : PoleIncidence B M) :
    Spatial.Inside B rows M (Stacked.project p R u) p := by
  obtain ⟨C⟩ := exists_chart s
  obtain ⟨i,j,mem,a,b⟩ := verified _ (g.straight C s base op vertices) (poles.project C p T)
  exact ⟨i,j,mem,g.witness s base (g.interior s base a),g.witness s base (g.interior s base b)⟩

theorem One.spatial {B : InteriorCharges.Board} {U : InteriorCharges.Pool}
    (verified : One B U) (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout B) M Q F T) :
    ∃ i, U i = true ∧ Witness (Stacked.project p R u) p (Interior.layout B) M i :=
  individual s base op vertices g verified

/-- Every side in an overfull group cannot be blocked simultaneously. -/
theorem every_group {B : InteriorCharges.Board}
    (checked : B.groups.all (InteriorCharges.excess B (fun _ => true)) = true)
    (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout B) M Q F T) (poles : PoleIncidence B M)
    (G : InteriorCharges.Group) (mem : G ∈ B.groups) :
    ∃ i ∈ G.sides, Witness (Stacked.project p R u) p (Interior.layout B) M i := by
  have th := List.all_eq_true.mp checked G mem
  simp only [InteriorCharges.excess,Bool.and_eq_true] at th
  exact strip_density s base op vertices g poles th.1.1 (Nat.le_of_ble_eq_true th.2)

section WidthThree
open InteriorCharges.Catalogue.N48R20595L28W3F49

theorem width_three (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout board) M Q F T) (poles : PoleIncidence board M) :
    Spatial.Inside board rows M (Stacked.project p R u) p ∧
    ∀ G ∈ board.groups, ∃ i ∈ G.sides,
      Witness (Stacked.project p R u) p (Interior.layout board) M i :=
  ⟨N48R20595L28W3F49.spatial s base op vertices g poles,
    every_group bothGroups s base op vertices g poles⟩

end WidthThree

section WidthFive
open InteriorCharges.Catalogue.N48R20595L28W5F51

theorem width_five (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout board) M Q F T) (poles : PoleIncidence board M) :
    Spatial.Inside board rows M (Stacked.project p R u) p ∧
    ∀ G ∈ board.groups, ∃ i ∈ G.sides,
      Witness (Stacked.project p R u) p (Interior.layout board) M i :=
  ⟨N48R20595L28W5F51.spatial s base op vertices g poles,
    every_group bothGroups s base op vertices g poles⟩

end WidthFive

#print axioms Outside.spatial
#print axioms Inside.spatial
#print axioms WithPoles.spatial
#print axioms One.spatial
#print axioms width_three
#print axioms width_five

end PlaneCharge.Catalogue
