import MarkedFlipSample
import MarkedFlipTwo

/-!
The two old pairs have four cells in total and share the triangle pbc.
The right pair undergoes the strict exchange. The left pair changes
its boundary diagonal. Assembly gives a five-cell marked traversal.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Mixed
open FiveSite

private theorem contained (P A B C R S T : Space) :
    ({P,A,B,C,R} : Set Space) ⊆ {A,R,S,T,P,B,C} ∧
    ({P,B,S,C,T} : Set Space) ⊆ {A,R,S,T,P,B,C} := by
  simp [Set.insert_subset_iff]

theorem sub_right : pairR.sites ⊆ region := by
  apply Finset.coe_subset.mp
  change (vertices right : Set Space) ⊆ (region : Set Space)
  rw [coe_vertices, right, points_range]
  simp only [region, Finset.coe_insert, Finset.coe_singleton]
  exact (contained p a b c r s t).1

theorem sub_left : pairL.sites ⊆ region := by
  apply Finset.coe_subset.mp
  change (vertices left : Set Space) ⊆ (region : Set Space)
  rw [coe_vertices, left, points_range]
  simp only [region, Finset.coe_insert, Finset.coe_singleton]
  exact (contained p a b c r s t).2

/-- Identify the marks before substituting real coordinates. This
keeps equality of finsets separate from normalization of the sites. -/
private theorem labeled_ends (P A B C D : Space) {n : ℕ} {u : Fin n → Finset Space}
    (f : Exchange (points P A B C D) u) :
    (Piece.pair (points P A B C D) rfl n u f).enter = {P,A,C} ∧
    (Piece.pair (points P A B C D) rfl n u f).leave = {P,B,C} := by
  have e0 : points P A B C D 0 = P := rfl
  have e1 : points P A B C D 1 = A := rfl
  have e2 : points P A B C D 2 = B := rfl
  have e3 : points P A B C D 3 = C := rfl
  simp only [Piece.enter,Piece.leave,e0,e1,e2,e3,and_self]

theorem right_ends : pairR.enter = {p,a,c} ∧ pairR.leave = {p,b,c} :=
  labeled_ends p a b c r changeR

theorem left_ends : pairL.enter = {p,b,c} ∧ pairL.leave = {p,s,c} :=
  labeled_ends p b s c t changeL

theorem common_mark : pairR.leave = pairL.enter :=
  right_ends.2.trans left_ends.1.symm

/-- No input hypotheses remain. The result uses the exact seven given
points, five tetrahedra, and the two marked outer triangles. -/
theorem mixed : ∃ chain : Fin 5 → Finset Space, HamiltonianMesh region chain ∧
    ({p,a,c} : Finset Space) ⊆ chain 0 ∧ ({p,s,c} : Finset Space) ⊆ chain 4 := by
  have both := assemble_two region pairR pairL sub_right sub_left two_hulls sides common_mark
  have size : pairR.size + pairL.size = 5 := rfl
  rw [size] at both
  obtain ⟨chain,mesh,first,last⟩ := both
  rw [right_ends.1] at first
  rw [left_ends.2] at last
  exact ⟨chain,mesh,first 0 rfl,last 4 rfl⟩

#print axioms mixed

end PolytopeGeometry.MarkedFlip.Check.Mixed
