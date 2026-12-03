import Std

set_option autoImplicit false

namespace DegreeFourSlopes.StrandSweep

/-- Count consecutive edges leaving ranks below the cut for ranks at or
above it. -/
def crossings (cut : Nat) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    (if a < cut ∧ cut ≤ b then 1 else 0) + crossings cut (b :: rest)

private theorem no_crossings_above (cut : Nat) (ranks : List Nat)
    (hAbove : ∀ r ∈ ranks, cut ≤ r) : crossings cut ranks = 0 := by
  induction ranks with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      have ha : ¬a < cut := Nat.not_lt.mpr (hAbove a (by simp))
      rw [crossings, if_neg (fun h => ha h.1), Nat.zero_add]
      exact ih (fun r hr => hAbove r (List.mem_cons.mpr (Or.inr hr)))

/-- A strictly increasing strand crosses each cut at most once. -/
theorem crossings_le_one (cut : Nat) (ranks : List Nat)
    (hIncreasing : ranks.Pairwise (· < ·)) : crossings cut ranks ≤ 1 := by
  induction ranks with
  | nil => exact Nat.zero_le _
  | cons a tail ih =>
    cases tail with
    | nil => exact Nat.zero_le _
    | cons b rest =>
      have hTail := (List.pairwise_cons.mp hIncreasing).2
      by_cases hb : cut ≤ b
      · have hAbove (r : Nat) (hr : r ∈ b :: rest) : cut ≤ r := by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hb
          · exact Nat.le_trans hb (Nat.le_of_lt ((List.pairwise_cons.mp hTail).1 r hr))
        rw [crossings, no_crossings_above cut (b :: rest) hAbove, Nat.add_zero]
        split <;> decide
      · rw [crossings, if_neg (fun h => hb h.2), Nat.zero_add]
        exact ih hTail

/-- In a partition of the relevant edges into increasing strands, the
sum of the crossing counts is bounded by the number of strands. -/
theorem sum_crossings_le_strands (cut : Nat) (strands : List (List Nat))
    (hIncreasing : ∀ strand ∈ strands, strand.Pairwise (· < ·)) :
    (strands.map (crossings cut)).sum ≤ strands.length := by
  induction strands with
  | nil => exact Nat.zero_le _
  | cons strand rest ih =>
    have hHead := crossings_le_one cut strand (hIncreasing strand (by simp))
    have hRest := ih (fun s hs => hIncreasing s (List.mem_cons.mpr (Or.inr hs)))
    change crossings cut strand + (rest.map (crossings cut)).sum ≤ rest.length + 1
    omega

end DegreeFourSlopes.StrandSweep

#print axioms DegreeFourSlopes.StrandSweep.crossings_le_one
#print axioms DegreeFourSlopes.StrandSweep.sum_crossings_le_strands
