import OpeningSelection
import PlaneCount

/-!
# Two density tests on actual spatial inputs

The first result is the ordinary density test, allowing up to three
rim vertices and no inserted sites on the candidate sides. The second
uses either of the two stored group tests, with their pole labels, and
allows additional intermediate vertices.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} [Fintype ι] {Q F : Finset Space} {R : HullRows Q ι} {u : ι}
    {p : Space} {T : Set (Finset Space)} {M : Labels} {A : Layout}
    {X E : Finset Nat} {B : InteriorCharges.Board} {G : InteriorCharges.Group}

theorem ordinary_density (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q) (g : Labelled A M Q F T)
    (size : 2 ≤ X.card) (rim : (rimSites A X).card ≤ 3)
    (eligible : ∀ i ∈ E, A.eligible i = true)
    (ends : ∀ i ∈ E, ∀ q, A.site i q ∈ X) (plain : ∀ i ∈ E, M.middle i = [])
    (excess : 2 * X.card < E.card + (rimSites A X).card.choose 2 + 3) :
    ∃ i ∈ E, let x := M.old A i false
             let y := M.old A i true
             let a := M.pole i false
             let b := M.pole i true
             CrossIn (Stacked.project p R u) {x,y,a} {x,y,b} ∧ Replacement p x y a b := by
  obtain ⟨C⟩ := exists_chart s
  have h := g.straight C s base op vertices
  have simple (j : Nat) (hj : j ∈ E) :
      ((drawing C p T M A).chain j).inner = [] := by
    change (M.middle j).map _ = _
    rw [plain j hj,List.map_nil]
  obtain ⟨i,hi,ok⟩ := crowded h size rim eligible ends simple excess
  have w := g.witness s base (g.usable s base (eligible i hi) ok)
  exact ⟨i,hi,w.plain (plain i hi)⟩

theorem strip_density (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (g : Labelled (Interior.layout B) M Q F T) (poles : PoleIncidence B M)
    (ok : InteriorCharges.qualifies B G = true)
    (excess : 2 * G.sites.length < G.sides.length + 3) :
    ∃ i ∈ G.sides, Witness (Stacked.project p R u) p (Interior.layout B) M i := by
  obtain ⟨C⟩ := exists_chart s
  let D := drawing C p T M (Interior.layout B)
  have h := g.straight C s base op vertices
  have good : ∀ i ∈ G.sides, B.eligible i = true := by
    simp only [InteriorCharges.qualifies,Bool.and_eq_true,List.all_eq_true] at ok
    exact fun i hi => (ok.2 i hi).1
  by_contra no
  have deny (i) (hi : i ∈ G.sides) : InteriorCharges.Blocked B (Interior.reality B D) i := by
    refine ⟨good _ hi,Bool.eq_false_iff.mpr ?_⟩
    intro yes
    have offer : Interior.Usable B D i := Interior.usable ⟨good _ hi,yes⟩
    exact no ⟨i,hi,g.witness s base (g.interior s base offer)⟩
  exact not_le_of_gt excess (Interior.density h (poles.project C p T) ok deny)

#print axioms ordinary_density
#print axioms strip_density

end PlaneCharge.Spatial
