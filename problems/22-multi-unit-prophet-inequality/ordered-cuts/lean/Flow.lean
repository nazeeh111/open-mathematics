import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace Prophet58.OrderedCuts

variable {R : Type*} [CommRing R]

/-- Reindex the incoming selection mass, with neither an edge out of slot
zero nor an edge from above capacity. Here K is one plus the capacity. -/
private theorem shift_selection_mass (K : ℕ) (y w : ℕ → R)
    (hzero : y 0 = 0) (hcap : y K = 0) :
    (∑ j ∈ range K, y (j + 1) * w j) =
      ∑ j ∈ range K, y j * w (j - 1) := by
  calc
    _ = ∑ j ∈ range (K + 1), y j * w (j - 1) := by
      rw [sum_range_succ']
      simp [hzero]
    _ = _ := by
      rw [sum_range_succ]
      simp [hcap]

private theorem sum_adjacent_differences (P : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, (P i - P (i + 1))) = P 0 - P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

/-- A Bellman layer contribution telescopes against any conserved occupancy
flow. The continuation increment E represents the excess term in the Bellman
equation. Time i counts elapsed draws, so V (i + 1) is the continuation value
after the current draw. Slot j ranges from zero through K - 1. -/
theorem bellman_flow_telescope
    (n K : ℕ) (x y V E : ℕ → ℕ → R)
    (hflow : ∀ i < n, ∀ j < K,
      x (i + 1) j = x i j - y i j + y i (j + 1))
    (hzero : ∀ i < n, y i 0 = 0)
    (hcap : ∀ i < n, y i K = 0)
    (hbellman : ∀ i < n, ∀ j < K, V i j = V (i + 1) j + E i j) :
    (∑ i ∈ range n, ∑ j ∈ range K,
      (y i j * (V (i + 1) j - V (i + 1) (j - 1)) + x i j * E i j)) =
      (∑ j ∈ range K, x 0 j * V 0 j) -
        (∑ j ∈ range K, x n j * V n j) := by
  let P (i : ℕ) := ∑ j ∈ range K, x i j * V i j
  change _ = P 0 - P n
  rw [← sum_adjacent_differences P n]
  apply sum_congr rfl
  intro i hi
  have hit : i < n := mem_range.mp hi
  have hnext :
      P (i + 1) = (∑ j ∈ range K, (x i j - y i j) * V (i + 1) j) +
        (∑ j ∈ range K, y i j * V (i + 1) (j - 1)) := by
    unfold P
    rw [← shift_selection_mass K (y i) (V (i + 1)) (hzero i hit) (hcap i hit),
      ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [hflow i hit j (mem_range.mp hj)]
    ring
  rw [hnext, sub_add_eq_sub_sub]
  unfold P
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [hbellman i hit j (mem_range.mp hj)]
  ring

/-- With k initial slots, one unit of initial mass, and zero terminal
potential, the sum is the initial Bellman value V 0 k. -/
theorem bellman_flow_initial_value
    (n k : ℕ) (x y V E : ℕ → ℕ → R)
    (hflow : ∀ i < n, ∀ j ≤ k,
      x (i + 1) j = x i j - y i j + y i (j + 1))
    (hzero : ∀ i < n, y i 0 = 0)
    (hcap : ∀ i < n, y i (k + 1) = 0)
    (hbellman : ∀ i < n, ∀ j ≤ k, V i j = V (i + 1) j + E i j)
    (hinitial : ∀ j ≤ k, x 0 j = if j = k then 1 else 0)
    (hterminal : ∀ j ≤ k, V n j = 0) :
    (∑ i ∈ range n, ∑ j ∈ range (k + 1),
      (y i j * (V (i + 1) j - V (i + 1) (j - 1)) + x i j * E i j)) = V 0 k := by
  rw [bellman_flow_telescope n (k + 1) x y V E
    (fun i hi j hj => hflow i hi j (Nat.le_of_lt_succ hj))
    hzero hcap (fun i hi j hj => hbellman i hi j (Nat.le_of_lt_succ hj))]
  have hfirst :
      (∑ j ∈ range (k + 1), x 0 j * V 0 j) = V 0 k := by
    calc
      _ = ∑ j ∈ range (k + 1), if j = k then V 0 j else 0 := by
        apply sum_congr rfl
        intro j hj
        rw [hinitial j (Nat.le_of_lt_succ (mem_range.mp hj))]
        split <;> simp
      _ = _ := by simp
  have hlast : (∑ j ∈ range (k + 1), x n j * V n j) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [hterminal j (Nat.le_of_lt_succ (mem_range.mp hj)), mul_zero]
  rw [hfirst, hlast, sub_zero]

#print axioms bellman_flow_telescope
#print axioms bellman_flow_initial_value

end Prophet58.OrderedCuts
