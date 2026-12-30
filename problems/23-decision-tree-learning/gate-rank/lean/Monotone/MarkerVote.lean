import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
Votes only guide a deterministic search. We may scale all votes to
natural numbers. An indicator seq takes value one on a controller.
No independence assumption is used in the sorted prefix argument.
-/
namespace CubeTree.Marker
open Finset

/-- Each first name has bad partners of total weight at most half.
The pair distribution is the product of the two weight lists.
a_ij is the scaled mass allocated to controls for that pair. -/
theorem voting {ι : Type} (S : Finset ι) (w : ι → ℕ)
    (bad good : ι → ι → ℕ) (D L : ℕ)
    (few : ∀ i ∈ S, 2 * ∑ j ∈ S, bad i j ≤ ∑ j ∈ S, w j)
    (share : ∀ i ∈ S, ∀ j ∈ S,
      D * w j ≤ D * bad i j + L * good i j) :
    D * (∑ i ∈ S, w i)^2 ≤ (2*L) * ∑ i ∈ S, w i * ∑ j ∈ S, good i j := by
  have row : ∀ i ∈ S, D * (∑ j ∈ S, w j) ≤ 2*L * ∑ j ∈ S, good i j := by
    intro i hi
    have h := sum_le_sum (share i hi)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
    have b := Nat.mul_le_mul_left D (few i hi)
    nlinarith only [h,b]
  have total := sum_le_sum (s := S)
    (fun i hi => Nat.mul_le_mul_left (w i) (row i hi))
  simp_rw [show ∀ x y : ℕ, x * (2 * L * y) = 2 * L * (x*y) from
    fun x y => Nat.mul_left_comm _ _ _] at total
  rw [← sum_mul, ← mul_sum] at total
  rw [sq, Nat.mul_left_comm D]
  exact total

/-- Discrete summation by parts with an explicit unit of slack.
Strictly sparse prefixes lose at least the weight of the first name. -/
theorem deficit (w v : ℕ → ℕ) (m : ℕ)
    (down : ∀ i < m, w (i+1) ≤ w i)
    (thin : ∀ r ≤ m, 0 < r → (∑ i ∈ range r, v i) < r) :
    (∑ i ∈ range m, v i * w i) + w 0 + m * w m ≤
      (∑ i ∈ range m, w i) + (1 + ∑ i ∈ range m, v i) * w m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun i hi => down i (by omega))
      (fun r hr hp => thin r (by omega) hp)
    have gap : 1 + (∑ i ∈ range m, v i) + v m ≤ m+1 := by
      have a := thin (m+1) le_rfl (by omega)
      rw [sum_range_succ] at a
      omega
    have ordered : (1 + (∑ i ∈ range m, v i) + v m) * w m + (m+1)*w (m+1) ≤
        (m+1)*w m + (1 + (∑ i ∈ range m, v i) + v m) * w (m+1) := by
      have d := down m (by omega)
      have h := Nat.mul_le_mul_right (w m - w (m+1)) gap
      rw [Nat.mul_sub, Nat.mul_sub] at h
      have p := Nat.mul_le_mul_left (1 + (∑ i ∈ range m, v i) + v m) d
      have q := Nat.mul_le_mul_left (m+1) d
      omega
    simp only [sum_range_succ]
    nlinarith only [ordered,prev]

/-- Some positive prefix of length r has at least r/L controllers.
Taking j to be its controller count gives the enumerated Lj range. -/
theorem dense_prefix (w seq : ℕ → ℕ) (m L : ℕ)
    (positive : 0 < w 0) (nonempty : 0 < m)
    (down : ∀ i < m, w (i+1) ≤ w i)
    (mass : (∑ i ∈ range m, w i) ≤ L * ∑ i ∈ range m, seq i * w i) :
    ∃ r ≤ m, 0 < r ∧ r ≤ L * ∑ i ∈ range r, seq i := by
  by_contra no
  have thin : ∀ r ≤ m, 0 < r → (∑ i ∈ range r, L * seq i) < r := by
    intro r hr hp
    rw [← mul_sum]
    exact lt_of_not_ge (fun h => no ⟨r,hr,hp,h⟩)
  have loss := deficit w (fun i => L * seq i) m down thin
  simp_rw [Nat.mul_assoc L] at loss
  have gap := Nat.mul_le_mul_right (w m) (thin m le_rfl nonempty)
  rw [Nat.succ_mul] at gap
  rw [← mul_sum, Nat.add_mul, Nat.one_mul] at loss
  omega

end CubeTree.Marker
