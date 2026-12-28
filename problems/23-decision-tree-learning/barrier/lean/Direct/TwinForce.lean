import Direct.TwinLocal

/-! A nonzero signed difference forces a path containing every differentiated input. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot Direct.Relay

variable {I : Type} [DecidableEq I] {S : Finset I} {t : Test I} {x : I → Bool}

theorem forcing_path (hit : face S.toList (label t) x ≠ 0) :
    ∃ y, (∀ j, j ∉ S → x j = y j) ∧ S ⊆ t.seen y := by
  induction t generalizing S x with
  | stop b =>
    by_cases e : S = ∅
    · exact ⟨x,fun _ _ => rfl,by simp [e]⟩
    have ne : S.toList ≠ [] := by simpa using e
    have same (v w : I → Bool) :
        label (.stop b) v = label (.stop b) w := rfl
    exact (hit (congrFun (fixed_zero same ne) x)).elim
  | ask i p u ih =>
    by_cases m : i ∈ S
    · obtain ⟨b,h⟩ := nonzero_branch m hit
      rw [branch_value (show i ∉ S.erase i by simp),Function.update_self] at h
      obtain ⟨y,r,a⟩ := ih b h
      have yi : y i = b := by
        simpa using (r i (show i ∉ S.erase i by simp)).symm
      refine ⟨y,?_,?_⟩
      · intro j n
        have off : j ≠ i := fun eq => n (eq.symm ▸ m)
        have z := r j (fun k => n (mem_erase.mp k).2)
        rwa [Function.update_of_ne off] at z
      rw [Test.seen,yi]
      intro j n
      by_cases q : j = i
      · exact mem_insert.mpr (Or.inl q)
      exact mem_insert_of_mem (a (mem_erase.mpr ⟨q,n⟩))
    rw [branch_value m] at hit
    obtain ⟨y,r,a⟩ := ih (x i) hit
    refine ⟨y,r,?_⟩
    rw [Test.seen,← r i m]
    exact a.trans (subset_insert ..)

end Direct.Twin
