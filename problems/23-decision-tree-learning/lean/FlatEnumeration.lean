import Lean

namespace DecisionTreeLearning.FlatEnumeration

/-- A finite scan policy with separate budgets for its two branching outcomes.
A forced move has one successor and can be charged no tokens. -/
inductive Scan : Nat → Nat → Type where
  | stop {rank missing : Nat} : Scan rank missing
  | forced {rank missing : Nat} (next : Scan rank missing) : Scan rank missing
  | branch {rank missing : Nat}
      (takeBranch : Scan rank (missing + 1))
      (skipBranch : Scan (rank + 1) missing) : Scan (rank + 1) (missing + 1)

/-- Counts terminal scan outcomes, including those later rejected. -/
def Scan.leaves : Scan rank missing → Nat
  | .stop => 1
  | .forced next => next.leaves
  | .branch takeBranch skipBranch => takeBranch.leaves + skipBranch.leaves

/-- Pascal's recurrence for the binomial coefficient `(rank + missing) choose rank`. -/
def capacity (rank missing : Nat) : Nat :=
  match rank, missing with
  | 0, _ => 1
  | _, 0 => 1
  | rank + 1, missing + 1 => capacity rank (missing + 1) + capacity (rank + 1) missing
termination_by rank + missing

private theorem capacity_pos (rank missing : Nat) : 0 < capacity rank missing := by
  cases rank with
  | zero => simp [capacity]
  | succ rank =>
    cases missing with
    | zero => simp [capacity]
    | succ missing =>
      rw [capacity]
      exact Nat.lt_of_lt_of_le (capacity_pos rank (missing + 1)) (Nat.le_add_right _ _)
termination_by rank + missing

theorem Scan.leaves_le_capacity (scan : Scan rank missing) :
    scan.leaves ≤ capacity rank missing := by
  induction scan with
  | stop => exact capacity_pos _ _
  | forced _ ih => exact ih
  | branch takeBranch skipBranch ihInclude ihExclude =>
    rw [capacity]
    exact Nat.add_le_add ihInclude ihExclude

theorem capacity_le_pow (rank missing : Nat) : capacity rank missing ≤ 2 ^ (rank + missing) := by
  cases rank with
  | zero => simpa [capacity] using Nat.two_pow_pos missing
  | succ rank =>
    cases missing with
    | zero => simpa [capacity] using Nat.two_pow_pos (rank + 1)
    | succ missing =>
      rw [capacity]
      have left := capacity_le_pow rank (missing + 1)
      have right := capacity_le_pow (rank + 1) missing
      rw [show rank + 1 + missing = rank + (missing + 1) by omega] at right
      calc
        capacity rank (missing + 1) + capacity (rank + 1) missing ≤
            2 ^ (rank + (missing + 1)) + 2 ^ (rank + (missing + 1)) :=
          Nat.add_le_add left right
        _ = 2 ^ (rank + 1 + (missing + 1)) := by
          rw [show rank + 1 + (missing + 1) = (rank + (missing + 1)) + 1 by omega,
            Nat.pow_succ, Nat.mul_two]
termination_by rank + missing

/-- Every actual fork decreases the total budget by one along either child. -/
theorem Scan.leaves_le_pow (scan : Scan rank missing) :
    scan.leaves ≤ 2 ^ (rank + missing) :=
  Nat.le_trans scan.leaves_le_capacity (capacity_le_pow rank missing)

example : capacity 2 2 = 6 := by simp [capacity]

#print axioms Scan.leaves_le_capacity
#print axioms Scan.leaves_le_pow

end DecisionTreeLearning.FlatEnumeration
