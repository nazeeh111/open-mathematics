import MarkedFlipTwo

/-!
The named order of the two pieces, for checking an explicit list of
tetrahedra as well as the existence result returned by assemble_two.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {p : Space}

def appended (X Y : Piece p) (i : Fin (X.size + Y.size)) : Finset Space :=
  if h : i.val < X.size then X.cells ⟨i.val,h⟩
  else Y.cells ⟨i.val - X.size, by omega⟩

theorem appended_mesh (A : Finset Space) (X Y : Piece p)
    (subX : X.sites ⊆ A) (subY : Y.sites ⊆ A)
    (cover : convexHull ℝ (A : Set Space) ⊆
      convexHull ℝ (X.sites : Set Space) ∪ convexHull ℝ (Y.sites : Set Space))
    (sep : X.Apart Y) (join : X.leave = Y.enter) :
    HamiltonianMesh A (appended X Y) := by
  have left (i : Fin X.size) :
      appended X Y ⟨i.val,by omega⟩ = X.cells i := by simp [appended, i.isLt]
  have right (i : Fin Y.size) :
      appended X Y ⟨X.size+i.val,by omega⟩ = Y.cells i := by
    simp [appended, Nat.not_lt.mpr (Nat.le_add_right X.size i.val)]
  have tetra (i : Fin (X.size + Y.size)) : (appended X Y i).card = 4 ∧
      appended X Y i ⊆ A ∧ affineSpan ℝ (appended X Y i : Set Space) = ⊤ := by
    have cell (B : Piece p) (sub : B.sites ⊆ A) (a : Fin B.size) :
        (B.cells a).card = 4 ∧ B.cells a ⊆ A ∧ affineSpan ℝ (B.cells a : Set Space) = ⊤ :=
      ⟨(B.mesh.tetra a).1,Finset.Subset.trans (B.mesh.tetra a).2.1 sub,(B.mesh.tetra a).2.2⟩
    unfold appended
    split
    · exact cell X subX _
    · exact cell Y subY _
  refine ⟨Nat.add_pos_left X.mesh.nonempty _,?_,tetra,?_,?_,?_⟩
  · intro i j h
    apply Fin.ext
    unfold appended at h
    split at h <;> split at h
    · have eq := congrArg Fin.val (X.mesh.distinct h)
      exact eq
    · exact ((sep.cross _ _).2 h).elim
    · exact ((sep.cross _ _).2 h.symm).elim
    · have eq := congrArg Fin.val (Y.mesh.distinct h)
      simp only at eq
      omega
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i =>
      convexHull_mono (Finset.coe_subset.mpr (tetra i).2.1)) ?_
    intro x hx
    apply Set.mem_iUnion.mpr
    rcases cover hx with h | h
    · rw [← X.mesh.covers] at h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨⟨i.val,by omega⟩,by rw [left]; exact hi⟩
    · rw [← Y.mesh.covers] at h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨⟨X.size+i.val,by omega⟩,by rw [right]; exact hi⟩
  · intro i j
    unfold appended
    split <;> split
    · exact X.mesh.meets _ _
    · exact (sep.cross _ _).1
    · exact (sep.cross _ _).1.symm
    · exact Y.mesh.meets _ _
  · have inside (B : Piece p) (i j : Fin B.size) (h : i.val + 1 = j.val) :
        (B.cells i ∩ B.cells j).card = 3 := by
      simpa only [Finset.filter_mem_eq_inter] using B.mesh.follows i j h
    have seam (i : Fin X.size) (j : Fin Y.size) (last : i.val + 1 = X.size)
        (first : j.val = 0) : (X.cells i ∩ Y.cells j).card = 3 := by
      rw [sep.seam join last first,X.exit_face.1]
    intro i j h
    rw [Finset.filter_mem_eq_inter]
    unfold appended
    split <;> split
    · exact inside X _ _ h
    · apply seam <;> simp only <;> omega
    · omega
    · apply inside Y
      simp only
      omega

#print axioms appended_mesh

end PolytopeGeometry.MarkedFlip
