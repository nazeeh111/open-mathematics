import Std

namespace ProphetThinning

/-- Number of unordered pairs among d deleted positions. -/
def pairs : Nat → Nat
  | 0 => 0
  | d + 1 => pairs d + d

theorem count_pairs (d : Nat) : 2 * pairs d = d * (d - 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [pairs, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases d with
    | zero => decide
    | succ j =>
      simp only [Nat.add_sub_cancel]
      simp [Nat.add_mul, Nat.mul_add]
      omega

/-- If at least k+1 positions are hits, count deletions only among
    k+1 designated hits. All other survivors can be disregarded. -/
theorem conditional_shortfall (k d survivors : Nat)
    (hdesignated : k + 1 - d ≤ survivors) (hd : d ≤ k + 1) :
    k - min k survivors ≤ pairs d := by
  cases d with
  | zero => simp [pairs]; omega
  | succ j =>
    simp only [pairs]
    omega

#print axioms count_pairs
#print axioms conditional_shortfall
end ProphetThinning
