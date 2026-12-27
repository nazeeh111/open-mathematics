import Direct.PilotEnable

/-! One support is enough through a failed subcube test. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {I : Type} [DecidableEq I] {S R C : Finset I}
  {j : I} {f : (I → Bool) → Bool} {x : I → Bool}

/-- Every relevant position after fixing j is still relevant before
fixing it, with the same control assignments. -/
theorem recover_edge {i : I} (h : sees f (insert j C) x i) :
    sees f C x i := by
  obtain ⟨u,v,a,b,d⟩ := h
  exact ⟨u,v,fun k m => a k (mem_insert_of_mem m),b,d⟩

/-- Retaining the successful control settings when falling back keeps
the old data pins and the new data probes inside a single support. -/
theorem keep_pins {r : ℕ} (c : permits f C r)
    (free : Disjoint S C) (out : j ∉ C)
    (active : f (Function.update x j false) ≠ f (Function.update x j true))
    (p : ∀ i ∈ S, pinned f j i (x i))
    (g : ∀ i ∈ R, sees f (insert j C) x i) :
    ∃ A : Finset I, S ∪ R ⊆ A ∧ A.card ≤ r ∧ ∀ i ∈ A, sees f C x i := by
  have e : ∀ i ∈ S ∪ R, sees f C x i := by
    intro i m
    rcases mem_union.mp m with a|b
    · exact pin_visible (p i a) (fun u => disjoint_left.mp free a u) out active
    exact recover_edge (g i b)
  exact ⟨S ∪ R,Subset.rfl,c x _ e,e⟩

end Direct.Relay
