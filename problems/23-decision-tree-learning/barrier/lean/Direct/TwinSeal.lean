import Direct.TwinCapacity

/-! A prefix keeps its credit under all compatible future control choices. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot Direct.Relay

variable {I : Type} [DecidableEq I] {C K x y : I → Bool}
  {t : Test I} {w : I → ℝ} {V : ℝ} {A B : Finset I}

theorem residual_capacity (ref : Capacity t C w V)
    (past : A ⊆ t.front K x) (ok : ∀ i ∈ t.front K x, x i = y i)
    (next : B ⊆ t.seen y) (sep : Disjoint A B) :
    (∑ i ∈ B, w i) ≤ V - (∑ i ∈ A, w i) ∧
    (t.toll C y : ℝ) + (∑ i ∈ B, w i) ≤ V - (∑ i ∈ A, w i) + 1 := by
  have p := (Test.extend (C := C) ok).1
  have slim := add_paid ref.positive sep (past.trans p) next
  constructor
  · linarith only [slim,ref.hard y]
  linarith only [slim,ref.pay y]

/-- A face disjoint from a recorded prefix must fit alongside all the
prefix calls. Its own coefficient supplies the paying extension. -/
theorem reserve_face (ref : Capacity t C w V)
    (past : A ⊆ t.front K x) (apart : Disjoint B (t.front K x))
    (hit : face B.toList (label t) x ≠ 0) :
    (∑ i ∈ A, w i) + (∑ i ∈ B, w i) ≤ V ∧
    (t.paid C K x : ℝ) ≤ 1+V - (∑ i ∈ A, w i) - (∑ i ∈ B, w i) := by
  obtain ⟨z,_,u,e⟩ := extend_face C apart hit
  have a : A ⊆ t.seen z := past.trans (subset_union_left.trans u)
  have j := add_paid ref.positive (apart.symm.mono_left past) a
    (subset_union_right.trans u)
  have l : (t.paid C K x : ℝ) ≤ (t.toll C z : ℝ) := by exact_mod_cast e
  exact ⟨j.trans (ref.hard z), by linarith only [j,l,ref.pay z]⟩

end Direct.Twin
