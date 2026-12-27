import Direct.RelayWords

/-! Checking containment and equality by the values of a mixed difference. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {A : Finset (I → Bool)}
   {S J : Finset I} {F : (I → Bool) → ℤ}

/-- Behaviour of a mixed difference on J for support S.
The coefficient argument supplying these properties is in the paper. -/
structure Response (F : (I → Bool) → ℤ) (J S : Finset I) : Prop where
  outside : ¬ J ⊆ S → ∀ y, F y = 0
  scope : depends F (S \ J)
  active : J ⊆ S → ∃ y, F y ≠ 0
  strict : J ⊆ S → J ≠ S → ∃ y z, F y ≠ F z

theorem positive_test (h : Response F J S) (a : J ⊆ S → covers A (S \ J)) :
    (∃ x ∈ A, F x ≠ 0) ↔ J ⊆ S := by
  refine ⟨?_,fun p => nonzero (a p) h.scope (h.active p)⟩
  rintro ⟨x,_,p⟩
  by_contra n
  exact p (h.outside n x)

theorem exact_test (h : Response F J S) (a : J ⊆ S → covers A (S \ J)) :
    (∃ x ∈ A, F x ≠ 0 ∧ ∀ y ∈ A, F y = F x) ↔ J = S := by
  constructor
  · rintro ⟨x,m,p,u⟩
    have sub := (positive_test h a).mp ⟨x,m,p⟩
    by_contra n
    obtain ⟨y,r,z,s,d⟩ := variation (a sub) h.scope (h.strict sub n)
    exact d ((u y r).trans (u z s).symm)
  rintro rfl
  obtain ⟨x,m,p⟩ := (positive_test h a).mpr Subset.rfl
  exact ⟨x,m,p,fun y _ => h.scope y x (by simp)⟩

end Direct.Relay
