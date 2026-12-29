import MarkedFlipExampleHull

/-!
The dual cycle abc, acx, axy, aby, bcy, abc omits cxy.
The omitted triangle and bcy have a projected crossing on cy.
The proof computes the omission from the closed list and applies
the theorem for a stacked triangular opening.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Triangular
open FiveSite
open Mixed (score score_eval)

def visit : Fin 6 → Fin 6 := ![0,1,2,3,4,0]

def tour := data.face ∘ visit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem no_three : ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k →
    (label i ∩ label j ∩ label k).card ≤ 1 := by decide

theorem incidence : SideIncidence data.triangles := by
  apply data.sides
  simp only [labels]
  exact no_three

theorem cycle : DualCycle data.triangles {a,b,c} tour := by
  rw [← face0]
  apply data.cycle label_inj visit 0 (by decide) rfl rfl
  · decide
  · simp only [labels]
    decide

theorem incoming : cycleEdge tour 0 = {a,c} := by
  rw [tour,data.edge_labels visit,labels,labels,
    show label (visit (0 : Fin 5).castSucc) ∩ label (visit (0 : Fin 5).succ) = {0,1} by decide]
  rw [Finset.image_insert, Finset.image_singleton]
  rfl

theorem outgoing : cycleEdge tour (Fin.last 4) = {b,c} := by
  rw [tour,data.edge_labels visit,labels,labels,show
    label (visit (Fin.last 4).castSucc) ∩ label (visit (Fin.last 4).succ) = {3,1} by decide]
  rw [Finset.image_insert, Finset.image_singleton]
  rfl

theorem omitted_face : omitted data.triangles tour = {data.face 5} :=
  data.single_omission label_inj visit 5 (by decide)

private theorem face_names (A C Y B X : Space) :
    ({1,2,3} : Finset Site).image (points A C Y B X) = {C,Y,B} ∧
    ({1,2,4} : Finset Site).image (points A C Y B X) = {C,Y,X} := by
  simp only [Finset.image_insert, Finset.image_singleton]
  constructor <;> rfl

private theorem named :
    data.face 4 = {c,y,b} ∧ data.face 5 = {c,y,x} := by
  have h := face_names a c y b x
  rw [FacetRows.face, FacetRows.face, labels,labels]
  exact h

private theorem projected (v : Space) :
    Stacked.project p data.rows 0 v = (1/(v 0+v 1+v 2)) • v := by
  change 0 + ((score (-1) (-1) (-1) 0 - (-1)) /
    (score (-1) (-1) (-1) 0 - score (-1) (-1) (-1) v)) • (v-0) = _
  have neg : score (-1) (-1) (-1) v = -(v 0 + v 1 + v 2) := by
    change (-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (-1:ℝ)*v 2 = _
    ring
  rw [map_zero,neg,zero_add,sub_zero,zero_sub,zero_sub,neg_neg,neg_neg]

theorem free_side :
    CrossIn (Stacked.project p data.rows 0) (data.face 4) (data.face 5) := by
  refine ⟨c,y,b,x,named.1,named.2,![1/4,1/4,1/2],
    ⟨1/4,3/4,by norm_num,by norm_num,by norm_num,?_⟩,
    3/16,13/16,by norm_num,by norm_num,by norm_num,?_⟩
  · rw [projected,projected]
    have cy : c 0+c 1+c 2 = 1 := by change (0:ℝ)+0+1 = 1; norm_num
    have yy : y 0+y 1+y 2 = 6 := by change (2:ℝ)+2+2 = 6; norm_num
    rw [cy,yy]
    funext i
    fin_cases i <;> norm_num [c,y,Pi.smul_apply,smul_eq_mul]
  · rw [projected,projected]
    have by' : b 0+b 1+b 2 = 1 := by change (0:ℝ)+1+0 = 1; norm_num
    have xy : x 0+x 1+x 2 = 13/4 := by change (1:ℝ)+1/4+2 = 13/4; norm_num
    rw [by',xy]
    funext i
    fin_cases i <;> norm_num [b,x,Pi.smul_apply,smul_eq_mul]

theorem every_omission : ∀ X ∈ data.triangles, X ∉ range tour →
    ∃ Y ∈ range tour, CrossIn (Stacked.project p data.rows 0) Y X := by
  intro X hx miss
  have mem : X ∈ omitted data.triangles tour := Finset.mem_filter.mpr ⟨hx,miss⟩
  rw [omitted_face,Finset.mem_singleton] at mem
  rw [mem]
  exact ⟨data.face 4,⟨4,rfl⟩,free_side⟩

/-- A nonvacuous triangular-opening application of the cycle theorem
with one omitted triangle. No theorem-specific premises remain. -/
theorem triangular_case :
    ∃ (n : ℕ) (cells : Fin n → Finset Space), HamiltonianMesh (insert p (vertices P)) cells ∧
      5 ≤ n ∧ n ≤ 6 ∧
      (∀ j, j.val = 0 → ({p,a,c} : Finset Space) ⊆ cells j) ∧
      (∀ j, j.val + 1 = n → ({p,b,c} : Finset Space) ⊆ cells j) := by
  have h := cycle_to_traversal stacked rank front triangulation incidence cycle
    incoming outgoing every_omission
  rw [omitted_face,Finset.card_singleton] at h
  exact h

#print axioms cycle
#print axioms free_side
#print axioms triangular_case

end PolytopeGeometry.MarkedFlip.Check.Triangular
