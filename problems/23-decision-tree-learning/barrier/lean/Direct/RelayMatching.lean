import Direct.RelayWords

/-! A matching replaces an unknown small hitting set. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {M E : Finset (Finset I)}
   {C : Finset I}

/-- The endpoints of a maximal matching cover all edges.
The second part uses a different cover, not known to the learner. -/
theorem endpoints (sub : M ⊆ E)
    (two : ∀ e ∈ E, e.card = 2)
    (sep : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)
    (maximal : ∀ a ∈ E, ∃ b ∈ M, ∃ i ∈ b, i ∈ a)
    (hit : ∀ e ∈ E, ∃ i ∈ e, i ∈ C) :
    (∀ a ∈ E, ∃ i ∈ a, i ∈ M.biUnion id) ∧
      (M.biUnion id).card ≤ 2*C.card := by
  constructor
  · intro a h
    obtain ⟨b,m,i,j,k⟩ := maximal a h
    exact ⟨i,k,mem_biUnion.mpr ⟨b,m,j⟩⟩
  have choice (e : {t // t ∈ M}) : ∃ i : {z // z ∈ C}, i.val ∈ e.val := by
    obtain ⟨i,j,k⟩ := hit e.val (sub e.property)
    exact ⟨⟨i,k⟩,j⟩
  choose f p using choice
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    by_contra n
    have bad := disjoint_left.mp (sep _ a.property _ b.property n) (p a)
    apply bad
    rw [eq]
    exact p b
  have size : M.card ≤ C.card := by simpa using Fintype.card_le_of_injective f inj
  calc
    _ ≤ ∑ e ∈ M, (id e).card := card_biUnion_le
    _ = ∑ _e ∈ M, 2 := sum_congr rfl (fun e m => two e (sub m))
    _ = 2*M.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ size

end Direct.Relay
