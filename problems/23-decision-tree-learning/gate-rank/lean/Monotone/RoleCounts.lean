import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Forced costs at departures, sparse interference from other layouts,
and summation over disjoint children. All parameters refer to one path. -/
namespace CubeTree.Pivot
open Finset
variable {I C : Type} [DecidableEq I]

/-- A virtual prefix can contain only the roles preceding the cut and
the probes that already obtained a one. -/
theorem early {ones before tested : Finset I} {k t : ℕ}
    (roles : ones ⊆ before ∪ tested)
    (low : before.card + t < k) (hit : k ≤ ones.card) :
    t < tested.card := by
  have z := (card_le_card roles).trans (card_union_le before tested)
  omega

theorem late {ones before tested : Finset I} {k t : ℕ}
    (roles : before ⊆ ones ∪ tested)
    (high : k + t < before.card) (miss : ones.card ≤ k) :
    t < tested.card := by
  have z := (card_le_card roles).trans (card_union_le ones tested)
  omega

theorem interference (epochs : Finset C) (block : Finset I) (layout used : C → Finset I)
    {L : ℕ} (localSteps : ∀ j ∈ epochs, used j ⊆ block ∩ layout j)
    (bound : ∀ j ∈ epochs, (block ∩ layout j).card ≤ L) :
    (epochs.biUnion used).card ≤ epochs.card * L := by
  classical
  calc
    _ ≤ ∑ j ∈ epochs, (used j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ epochs, L := sum_le_sum (fun j hj =>
      (card_le_card (localSteps j hj)).trans (bound j hj))
    _ = _ := by simp

theorem totalChildren (colors : Finset C) (read : Finset I) (children : C → Finset I)
    {b d : ℕ} (count : b ≤ colors.card)
    (paid : ∀ j ∈ colors, d ≤ (children j).card)
    (inside : ∀ j ∈ colors, children j ⊆ read)
    (different : ∀ i ∈ colors, ∀ j ∈ colors, i ≠ j → Disjoint (children i) (children j)) :
    b*d ≤ read.card := by
  classical
  have pair : Set.PairwiseDisjoint (↑colors : Set C) children := by
    intro i hi j hj ne
    exact different i hi j hj ne
  have sub : colors.biUnion children ⊆ read := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact inside j hj hx
  calc
    _ ≤ colors.card*d := Nat.mul_le_mul_right _ count
    _ = ∑ _j ∈ colors, d := by simp
    _ ≤ ∑ j ∈ colors, (children j).card := sum_le_sum paid
    _ = (colors.biUnion children).card := (card_biUnion pair).symm
    _ ≤ read.card := card_le_card sub

/-- Distributing the middle layer cyclically loses at most one word
per good layout. -/
theorem middleMass {M B g z : ℕ} (many : 3*M ≤ 4*g)
    (growth : 3*M ≤ B) (positive : 0 < M)
    (cycles : g * (B/M) ≤ z) : B ≤ 2*z := by
  have h := Nat.mod_add_div B M
  have s := Nat.mod_lt B positive
  have big := Nat.mul_le_mul_right (B/M) many
  nlinarith

/-- Compare forced probes with the proposed depth cap in the second family.
This is twice the difference of their base-two logarithms, rounded down. -/
theorem margin {h : ℕ} (start : 152 ≤ h) :
    1063*h+20 < 7*h^2 := by
  nlinarith [Nat.mul_self_le_mul_self start]

theorem recordBound {u x t : ℕ} (budget : 512 + u*(x+1) ≤ t) :
    3*t + u*(x+1) + t + 512 + 3*t ≤ 8*t := by omega

end CubeTree.Pivot
