import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
Counting subsets of agreement rows, and the mass of the unique-winner
event. These lemmas are finite and do not depend on the choice of field.
-/
namespace CubeTree.GridTerms
open Finset

/-- Each graph contributes exactly two to the power of its number of
agreements. Count the same pairs by their chosen row set instead. -/
theorem tally {R T : Type} [DecidableEq R]
    (rows : Finset R) (others : Finset T) (meet : T → Finset R)
    (inside : ∀ i ∈ others, meet i ⊆ rows) :
    (∑ i ∈ others, 2^(meet i).card) =
      ∑ a ∈ rows.powerset, (others.filter (fun i => a ⊆ meet i)).card := by
  have sub : ∀ i ∈ others, (rows.powerset.filter (fun a => a ⊆ meet i)) =
      (meet i).powerset := by
    intro i hi
    ext a
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (inside i hi),h⟩⟩
  calc
    _ = ∑ i ∈ others, ∑ a ∈ rows.powerset, if a ⊆ meet i then 1 else 0 := by
      refine sum_congr rfl ?_
      intro i hi
      rw [← sum_filter, sub i hi]
      simp
    _ = ∑ a ∈ rows.powerset, ∑ i ∈ others, if a ⊆ meet i then 1 else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl ?_
      intro a _
      rw [← sum_filter]
      simp

/-- Falling factorial counts all ordered pairs of distinct winners.
They suffice to control the loss in passing to a single winner. -/
theorem one_winner {I : Type} (s : Finset I) (n : I → ℕ) :
    (∑ i ∈ s, n i) ≤ (s.filter (fun i => n i = 1)).card +
      ∑ i ∈ s, n i * (n i - 1) := by
  have cc : (s.filter (fun i => n i = 1)).card =
      ∑ i ∈ s, if n i = 1 then 1 else 0 := by
    rw [← sum_filter]
    simp
  rw [cc, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : n i = 1
  · simp [h]
  by_cases zero : n i = 0
  · simp [zero]
  have pos : 1 ≤ n i - 1 := by omega
  have p := Nat.mul_le_mul_left (n i) pos
  rw [if_neg h, zero_add]
  simpa using p

/-- With three distinct data markers, every data score strictly
beats the score of every unmarked control. Scores are tripled. -/
theorem strict_score {votes : ℕ} (bound : votes ≤ 6) :
    votes < 3 + 4 := by omega

/-- The scaled probability calculation for the gated greedy example.
Mass is measured in units of 1/N. Each early leaf is wrong on at
least 1/256 of its mass, and each surviving node carries 1/H. -/
theorem early {earlyMass err nodes N H : ℕ}
    (positive : 0 < N)
    (loss : earlyMass ≤ 256 * err)
    (budget : 512 * err ≤ N)
    (reach : H * N ≤ H * earlyMass + N * nodes) :
    H ≤ 2 * nodes := by
  have half : 2 * earlyMass ≤ N := by omega
  have raised := Nat.mul_le_mul_left H half
  apply Nat.le_of_mul_le_mul_left _ positive
  nlinarith only [raised,reach]

end CubeTree.GridTerms
