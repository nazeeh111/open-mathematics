import Direct.RelayPermute

/-! The leading coefficient supplies the two response criteria. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S J : Finset I}
   {f : (I → Bool) → ℤ}

theorem factor_face (a : J ⊆ S) :
    face S.toList f = face (S \ J).toList (face J.toList f) := by
  rw [← split_face]
  apply permute
  have h : List.Nodup (J.toList ++ (S \ J).toList) := by
    refine List.nodup_append.mpr ⟨nodup_toList _, nodup_toList _, ?_⟩
    intro i u v
    exact (mem_sdiff.mp (mem_toList.mp v)).2 (mem_toList.mp u)
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) h).mpr
  intro i
  simp only [mem_toList,List.mem_append,mem_sdiff]
  have e : i ∈ J → i ∈ S := fun u => a u
  tauto

/-- Nonzero full differences imply both exterior tests on every subset,
including when a proper superset has the very same support price. -/
theorem full_response (s : depends f S)
    (h : ∃ y, face S.toList f y ≠ 0) :
    Response (face J.toList f) J S := by
  obtain ⟨y,m⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro e u
    have b : ¬ J.toList.toFinset ⊆ S := by simpa
    rw [skipped s b]
  · simpa using face_scope J.toList s
  · intro a
    by_contra! no
    have g : face J.toList f = fun _ => 0 := funext no
    rw [factor_face a,g,zero_face] at m
    exact m rfl
  · intro a ne
    by_contra! fixed
    have e : (S \ J).toList ≠ [] := by
      intro eq
      apply ne
      exact Subset.antisymm a (sdiff_eq_empty_iff_subset.mp (by simpa using eq))
    rw [factor_face a,fixed_zero fixed e] at m
    exact m rfl

/-- No assignment on the exterior can affect the full difference. -/
theorem full_constant (s : depends f S) (x y : I → Bool) :
    face S.toList f x = face S.toList f y :=
  face_scope S.toList s x y (by simp)

end Direct.Relay
