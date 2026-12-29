import MarkedFlipAssembly

/-!
The assembly theorem for two adjoining pieces. The hypotheses can be
checked one region at a time. Only the original cells figure in Apart.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {p : Space}

theorem Piece.old_cover (B : Piece p) {x : Space} (hx : x ∈ convexHull ℝ (B.sites : Set Space)) :
    ∃ X, B.hasOld X ∧ x ∈ convexHull ℝ (X : Set Space) := by
  cases B with
  | keep X _ _ _ => exact ⟨X, rfl, hx⟩
  | pair P _ _ _ f =>
    change x ∈ convexHull ℝ (FiveSite.vertices P : Set Space) at hx
    rw [← f.old.covers] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨original P i, ⟨i,rfl⟩, hi⟩

/-- Assemble two marked pieces on one common apex. In particular the
result includes the first and last faces specified by the two pieces. -/
theorem assemble_two (A : Finset Space) (X Y : Piece p)
    (subX : X.sites ⊆ A) (subY : Y.sites ⊆ A)
    (cover : convexHull ℝ (A : Set Space) ⊆
      convexHull ℝ (X.sites : Set Space) ∪ convexHull ℝ (Y.sites : Set Space))
    (sep : X.Apart Y) (join : X.leave = Y.enter) :
    ∃ t : Fin (X.size + Y.size) → Finset Space, HamiltonianMesh A t ∧
      (∀ j, j.val = 0 → X.enter ⊆ t j) ∧
      (∀ j, j.val + 1 = X.size + Y.size → Y.leave ⊆ t j) := by
  let B : Fin 2 → Piece p := ![X, Y]
  have sub (i : Fin 2) : (B i).sites ⊆ A := by
    fin_cases i
    · exact subX
    · exact subY
  have uses (i : Fin 2) (C : Finset Space) (h : (B i).hasOld C) : C ⊆ A :=
    Finset.Subset.trans ((B i).old_subset h) (sub i)
  have fills : ∀ x ∈ convexHull ℝ (A : Set Space), ∃ i C, (B i).hasOld C ∧
      x ∈ convexHull ℝ (C : Set Space) := by
    intro x hx
    rcases cover hx with h | h
    · exact ⟨0,X.old_cover h⟩
    · exact ⟨1,Y.old_cover h⟩
  have apart : ∀ i j : Fin 2, i ≠ j → (B i).Apart (B j) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact sep
    · exact sep.symm
    · exact (h rfl).elim
  have link : ∀ i j : Fin 2, i.val + 1 = j.val → (B i).leave = (B j).enter := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h
    exact join
  have total : (∑ i, (B i).size) = X.size + Y.size :=
    by simp [B, Fin.sum_univ_succ]
  have h := assemble A B (by decide) uses fills apart link
  rw [total] at h
  obtain ⟨t,mesh,first,last⟩ := h
  exact ⟨t,mesh,fun j hj => first 0 j rfl hj,fun j hj => last 1 j rfl hj⟩

#print axioms assemble_two

end PolytopeGeometry.MarkedFlip
