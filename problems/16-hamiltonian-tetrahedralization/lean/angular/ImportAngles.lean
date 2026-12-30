import OpeningCatalogue
import OpeningExample
import PlaneTests

/-! Independent consumers of all four kinds of catalogue results. -/

noncomputable section
open PolytopeGeometry PolytopeGeometry.MarkedFlip
open scoped Classical
open PlaneCharge PlaneCharge.Spatial
namespace ChargeAudit

variable {ι : Type} [Fintype ι] {Q F : Finset Space} {R : HullRows Q ι} {u : ι}
    {p : Space} {T : Set (Finset Space)} {M : Labels}
    (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)

section Outer
open ThreeTurnCharges.Catalogue.Order44Record427Opening20
include s base op vertices in
theorem outside (lab : Labelled (Ordinary.layout board) M Q F T) :
    ∃ r ∈ rows, Witness (Stacked.project p R u) p (Ordinary.layout board) M r.1 ∧
      Witness (Stacked.project p R u) p (Ordinary.layout board) M r.2 :=
  Catalogue.Order44Record427Opening20.spatial s base op vertices lab
end Outer

section Inner
open InteriorCharges.Catalogue.N52R1L14W3F14
include s base op vertices in
theorem inside (lab : Labelled (Interior.layout board) M Q F T) :
    ∃ i j, InteriorCharges.row board rows i j = true ∧
      Witness (Stacked.project p R u) p (Interior.layout board) M i ∧
      Witness (Stacked.project p R u) p (Interior.layout board) M j :=
  Catalogue.N52R1L14W3F14.spatial s base op vertices lab
end Inner

section Individual
open InteriorCharges.Individual.W3F23Skip48
include s base op vertices in
theorem single (lab : Labelled (Interior.layout board) M Q F T) :
    ∃ i, InteriorCharges.Individual.incident board holes i = true ∧
      Witness (Stacked.project p R u) p (Interior.layout board) M i :=
  Catalogue.W3F23Skip48.spatial s base op vertices lab
end Individual

section Density
open InteriorCharges.Catalogue.N48R20595L28W3F49
include s base op vertices in
theorem selected_with_groups (lab : Labelled (Interior.layout board) M Q F T)
    (poles : PoleIncidence board M) :
    Spatial.Inside board rows M (Stacked.project p R u) p ∧
    ∀ G ∈ board.groups, ∃ i ∈ G.sides,
      Witness (Stacked.project p R u) p (Interior.layout board) M i :=
  Catalogue.width_three s base op vertices lab poles
end Density

#check ordinary_trace
#check interior_trace
#check ordinary_density
#check strip_density
#check Catalogue.width_five
#check growing
#check free_or_aligned
#check Witness.plain

#print axioms outside
#print axioms inside
#print axioms single
#print axioms selected_with_groups
#print axioms PlaneCharge.Example.actual_change
#print axioms PlaneCharge.Tests.two_charges
#print axioms PlaneCharge.Tests.aligned_only
#print axioms PlaneCharge.Tests.terminal
end ChargeAudit
