import Direct.PilotBranch

/-! Deleting an unwitnessed position and testing only mentioned variables. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {A B : Finset (Finset I)}
  {P : Finset I} {i : I}

def hole (A B : Finset (Finset I)) (x : Finset I) : Prop :=
  (∀ r ∈ A, ¬ r ⊆ x) ∧ ∀ r ∈ B, ¬ Disjoint r x

theorem deletion (minimal : ∀ q ∈ A, q ⊆ P → P ⊆ q) (m : i ∈ P)
    (hits : ∀ q ∈ B, ¬ Disjoint P q) (miss : ∀ q ∈ B, P ∩ q ≠ {i}) :
    hole A B (P.erase i) := by
  constructor
  · intro q h s
    exact (mem_erase.mp (s (minimal q h (s.trans (erase_subset ..)) m))).1 rfl
  intro q h d
  apply miss q h
  have t : ∀ j ∈ P, j ∈ q → j = i := by
    intro j a b
    by_cases e : j = i
    · exact e
    exact False.elim (disjoint_left.mp d b (mem_erase.mpr ⟨e,a⟩))
  obtain ⟨j,u,w⟩ := not_disjoint_iff.mp (hits q h)
  have a := t j u w
  subst j
  ext k
  rw [mem_inter,mem_singleton]
  exact ⟨fun ⟨y,z⟩ => t k y z, by rintro rfl; exact ⟨u,w⟩⟩

/-- Unmentioned positions cannot turn a search on a small residual
support into a false certificate of totality. -/
theorem reduce (U x : Finset I)
    (a : ∀ p ∈ A, p ⊆ U) (b : ∀ p ∈ B, p ⊆ U) :
    hole A B x ↔ hole A B (x ∩ U) := by
  constructor
  · rintro ⟨l,r⟩
    refine ⟨fun p h t => l p h (t.trans inter_subset_left),?_⟩
    intro p h
    obtain ⟨i,u,v⟩ := not_disjoint_iff.mp (r p h)
    exact not_disjoint_iff.mpr ⟨i,u,mem_inter.mpr ⟨v,b p h u⟩⟩
  rintro ⟨l,r⟩
  refine ⟨?_,fun p h d => r p h (Disjoint.mono_right inter_subset_left d)⟩
  intro p h t
  exact l p h (fun _ u => mem_inter.mpr ⟨t u,a p h u⟩)

end Direct.Pilot
