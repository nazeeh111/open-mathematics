import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic

namespace OrbitPairParity

/-- An orbit restriction has weight twice its number of odd pairs. The
parity of its number of two-element subsets recovers the latter count. -/
theorem pair_count (k : ℕ) : (2*k).choose 2 % 2 = k % 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ]
    change ((2*k+1)+1).choose (1+1) % 2 = (k+1)%2
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_succ_succ,
        Nat.choose_one_right]
    change (2*k+1+(2*k+(2*k).choose 2)) % 2 = (k+1)%2
    omega

/-- Double-count all row/pair incidences inside a single finite orbit.
A row contributes its signed multiplicity times its half-weight parity.
Every off-diagonal entry is indexed by an actual two-element edge set. -/
theorem family_half_weight {ρ E : Type*} [DecidableEq E] (rows : Finset ρ) (orbit : Finset E)
    (support : ρ → Finset E) (weight half : ρ → ZMod 2)
    (inside : ∀ r ∈ rows, support r ⊆ orbit)
    (row_count : ∀ r ∈ rows, half r = ((support r).card.choose 2 : ZMod 2))
    (off_diagonal : ∀ q ∈ orbit.powersetCard 2,
      (∑ r ∈ rows, if q ∈ (support r).powersetCard 2 then weight r else 0) = 0) :
    (∑ r ∈ rows, weight r * half r) = 0 := by
  classical
  have row_sum (r) (hr : r ∈ rows) :
      (∑ q ∈ orbit.powersetCard 2, if q ∈ (support r).powersetCard 2 then weight r else 0) =
        weight r * half r := by
    rw [← Finset.sum_filter]
    have restrict : (orbit.powersetCard 2).filter (· ∈ (support r).powersetCard 2) =
        (support r).powersetCard 2 := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨Finset.powersetCard_mono (inside r hr) h, h⟩⟩
    rw [restrict, Finset.sum_const, Finset.card_powersetCard, row_count r hr, nsmul_eq_mul,
      mul_comm]
  calc
    _ = ∑ r ∈ rows, ∑ q ∈ orbit.powersetCard 2,
          if q ∈ (support r).powersetCard 2 then weight r else 0 :=
      Finset.sum_congr rfl (fun r hr => (row_sum r hr).symm)
    _ = ∑ q ∈ orbit.powersetCard 2, ∑ r ∈ rows,
          if q ∈ (support r).powersetCard 2 then weight r else 0 := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero off_diagonal

/-- When each restricted support contains 2k edges, its contribution to
the detector is the parity of k. Weights may vary from row to row. -/
theorem paired_support_family {ρ E : Type*} [DecidableEq E] (rows : Finset ρ) (orbit : Finset E)
    (support : ρ → Finset E) (weight : ρ → ZMod 2) (k : ρ → ℕ)
    (inside : ∀ r ∈ rows, support r ⊆ orbit)
    (paired : ∀ r ∈ rows, (support r).card = 2 * k r)
    (off_diagonal : ∀ q ∈ orbit.powersetCard 2,
      (∑ r ∈ rows, if q ∈ (support r).powersetCard 2 then weight r else 0) = 0) :
    (∑ r ∈ rows, weight r * (k r : ZMod 2)) = 0 := by
  apply family_half_weight rows orbit support weight _ inside _ off_diagonal
  intro r hr
  rw [paired r hr]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (pair_count (k r)).symm

/-- Weight the orbit readouts and sum over all rows. The edge orbit
support is literally the intersection of the row support and the orbit. -/
theorem orbit_detector_zero {ρ E O : Type*} [DecidableEq E]
    (rows : Finset ρ) (orbits : Finset O) (edges : O → Finset E) (support : ρ → Finset E)
    (weight : ρ → ZMod 2) (character : O → ZMod 2) (k : O → ρ → ℕ)
    (paired : ∀ o ∈ orbits, ∀ r ∈ rows, (support r ∩ edges o).card = 2 * k o r)
    (off_diagonal : ∀ o ∈ orbits, ∀ q ∈ (edges o).powersetCard 2,
      (∑ r ∈ rows, if q ∈ (support r ∩ edges o).powersetCard 2 then weight r else 0) = 0) :
    (∑ r ∈ rows, ∑ o ∈ orbits, character o * (weight r * (k o r : ZMod 2))) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro o ho
  rw [← Finset.mul_sum, paired_support_family rows (edges o) (fun r => support r ∩ edges o)
    weight (k o) (fun _ _ => Finset.inter_subset_right) (paired o ho) (off_diagonal o ho),
    mul_zero]

#print axioms orbit_detector_zero
#print axioms family_half_weight
#print axioms paired_support_family
#print axioms pair_count
end OrbitPairParity
