import MarkedFlipDisk
import MarkedFlipWitness
import MarkedFlipExplicit

/-!
One central projection, two visited surface triangles, and two omitted
surface triangles. This example tests the surface-only interface and
also records the stronger, explicitly ordered five-cell result.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Mixed

/-- Central projection onto 5x+5y+4z=2 from the origin. -/
def picture (x : Space) : Space := rayPoint p x (2 / score 5 5 4 x)

theorem correct_rays (x : Space) (hx : x ∈ region) (ne : x ≠ p) :
    ∃ u : ℝ, 0 < u ∧ picture x = rayPoint p x u := by
  have pos : ∀ v ∈ region, v = p ∨ 0 < score 5 5 4 v := by
    norm_num [region,p,a,b,c,r,s,t,score_eval]
  exact ⟨_,div_pos (show (0:ℝ) < 2 by norm_num) ((pos x hx).resolve_left ne),rfl⟩

theorem on_screen (x : Space) (hx : x ∈ region) (ne : x ≠ p) :
    score 5 5 4 (picture x) = 2 := by
  have pos : ∀ v ∈ region, v = p ∨ 0 < score 5 5 4 v := by
    norm_num [region,p,a,b,c,r,s,t,score_eval]
  have nz := ((pos x hx).resolve_left ne).ne'
  simp [picture,rayPoint,p,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz]

private theorem visited_labels (i : Fin 2) : visitedBases i = (used i).image site := by
  fin_cases i
  · change ({a,b,c} : Finset Space) = ({0,5,6} : Finset (Fin 7)).image site
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    rfl
  · change ({b,s,c} : Finset Space) = ({5,2,6} : Finset (Fin 7)).image site
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    rfl

private theorem omitted_labels (j : Fin 2) : omittedBases j = (unused j).image site := by
  fin_cases j
  · change ({a,b,r} : Finset Space) = ({0,5,1} : Finset (Fin 7)).image site
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    rfl
  · change ({b,s,t} : Finset Space) = ({5,2,3} : Finset (Fin 7)).image site
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    rfl

private theorem host_inj : Function.Injective visitedBases := by
  intro i j h
  rw [visited_labels,visited_labels] at h
  have inj : Function.Injective used := by unfold Function.Injective; decide
  exact inj (Finset.image_injective distinct_sites h)

private theorem omissions_inj : Function.Injective omittedBases := by
  intro i j h
  rw [omitted_labels,omitted_labels] at h
  have inj : Function.Injective unused := by unfold Function.Injective; decide
  exact inj (Finset.image_injective distinct_sites h)

private theorem disjoint (j i : Fin 2) : omittedBases j ≠ visitedBases i := by
  rw [visited_labels,omitted_labels]
  have ne : ∀ j i, unused j ≠ used i := by decide
  exact fun h => ne j i (Finset.image_injective distinct_sites h)

private theorem marked_steps (i : Fin 2) :
    ((edges i.castSucc).card = 2 ∧ edges i.castSucc ⊆ visitedBases i) ∧
    ((edges i.succ).card = 2 ∧ edges i.succ ⊆ visitedBases i) ∧
    edges i.castSucc ≠ edges i.succ := by
  rw [visited_labels]
  exact basic_steps i

private theorem free_in_picture (j : Fin 2) :
    ∃ i, CrossIn picture (visitedBases i) (omittedBases j) := by
  fin_cases j
  · refine ⟨0,a,b,c,r,rfl,rfl,![1/5,1/5,0],
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩,
      3/5,2/5,by norm_num,by norm_num,by norm_num,?_⟩
    all_goals
      funext i
      fin_cases i <;> norm_num [picture,rayPoint,p,a,b,c,r,score_eval,Pi.smul_apply,smul_eq_mul]
  · refine ⟨1,b,s,c,t,rfl,rfl,![-8/13,2/13,14/13],
      ⟨5/26,21/26,by norm_num,by norm_num,by norm_num,?_⟩,
      2/13,11/13,by norm_num,by norm_num,by norm_num,?_⟩
    all_goals
      funext i
      fin_cases i <;> norm_num [picture,rayPoint,p,b,s,c,t,score_eval,Pi.smul_apply,smul_eq_mul]

/-- Application of the general surface theorem, with every input
discharged over the real coordinates of this example. -/
theorem from_picture :
    ∃ (n : ℕ) (cells : Fin n → Finset Space), HamiltonianMesh region cells ∧
      4 ≤ n ∧ n ≤ 6 ∧
      (∀ j, j.val = 0 → ({p,a,c} : Finset Space) ⊆ cells j) ∧
      (∀ j, j.val + 1 = n → ({p,s,c} : Finset Space) ⊆ cells j) :=
  from_surface (H := visitedBases) (D := omittedBases) a s c surface (by decide)
    host_inj omissions_inj disjoint edges marked_steps link_ends.1 link_ends.2 rim_in rim_out picture correct_rays
    free_in_picture

/-- The explicit mixed order attains the intermediate count five.
All seven vertices are extreme and occur in the listed cells. -/
theorem end_to_end : IsVertexSet region ∧ region.card = 7 ∧ HamiltonianMesh region chain ∧
    (∀ v ∈ region, ∃ i, v ∈ chain i) ∧
    ({p,a,c} : Finset Space) ⊆ chain 0 ∧ chain 0 ∩ chain 1 = {a,c,r} ∧
    chain 1 ∩ chain 2 = {b,c,r} ∧ chain 2 ∩ chain 3 = {p,b,c} ∧
    chain 3 ∩ chain 4 = {p,c,t} ∧ ({p,s,c} : Finset Space) ⊆ chain 4 :=
  ⟨vertices_real,seven,exact_mesh,fun _ h => vertices_used vertices_real exact_mesh h,exact_contacts⟩

#print axioms on_screen
#print axioms from_picture
#print axioms end_to_end

end PolytopeGeometry.MarkedFlip.Check.Mixed
