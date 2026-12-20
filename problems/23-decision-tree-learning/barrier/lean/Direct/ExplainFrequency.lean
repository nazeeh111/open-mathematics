import Direct.ExplainScan

/-! The hit probability improves with the order of the difference. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

variable {I J K : Type} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {p : Finset I → Finset J → K}
  {S : Finset I} {t : ℕ}

def samples (p : Finset I → Finset J → K) (S : Finset I) (Z : Finset J) :=
  univ.filter fun X => delta S (fun A => p A Z) X ≠ 0

/-- A derivative using 2^r evaluations needs a proportionally smaller
sample budget. The bound is uniform over all live prefixes. -/
theorem live.frequency (ok : live p S) (low : totalBelow t p) :
    size I * size J ≤ (∑ Z, (samples p S Z).card) * 2^(t-1-S.card) := by
  obtain ⟨U,T,sub,top,h⟩ := ok.enlarge low
  let Zs := univ.filter (fun Z => raw p U Z ≠ 0)
  have pop : size J ≤ Zs.card * 2^T.card := plentiful top.nonzero
  have key (Z) (hz : Z ∈ Zs) : size I ≤ (samples p S Z).card * 2^(U \ S).card := by
    rw [size,← card_univ]
    apply refill
    intro X _
    obtain ⟨Y,e,nz⟩ := delta_free (fun A => p A Z) sub
      (top.at_mask (mem_filter.mp hz).2) X
    exact ⟨Y,mem_filter.mpr ⟨mem_univ _,nz⟩,e⟩
  have small : size I * Zs.card ≤ (∑ Z, (samples p S Z).card) * 2^(U \ S).card := by
    rw [sum_mul,mul_comm (size I)]
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ Zs))
    simpa using sum_le_sum key
  have le : (U \ S).card + T.card ≤ t-1-S.card := by
    have := card_sdiff_add_card_eq_card sub
    omega
  refine (Nat.mul_le_mul_left (size I) pop).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ small).trans ?_
  rw [mul_assoc,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)

end Direct.Explain
