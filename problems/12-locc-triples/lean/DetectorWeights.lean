import Std.Tactic

namespace LOCC.DetectorWeights

/-- A finite list of (scaled weight, eigenvalue) pairs. -/
abbrev Entries := List (Int × Int)

def mass : Entries → Int
  | [] => 0
  | (weight, _) :: tail => weight + mass tail

def weightedSum : Entries → Int
  | [] => 0
  | (weight, value) :: tail => weight * value + weightedSum tail

def positiveExcess (threshold : Int) : Entries → Int
  | [] => 0
  | (_, value) :: tail => max (value - threshold) 0 + positiveExcess threshold tail

private theorem term_bound (cap threshold weight value : Int)
    (nonnegative : 0 ≤ weight) (bounded : weight ≤ cap) :
    weight * value ≤ threshold * weight + cap * max (value - threshold) 0 := by
  have bound : weight * (value - threshold) ≤ cap * max (value - threshold) 0 := by
    by_cases positive : 0 ≤ value - threshold
    · rw [Int.max_eq_left positive]
      exact Int.mul_le_mul_of_nonneg_right bounded positive
    · have negative : value - threshold ≤ 0 := by omega
      rw [Int.max_eq_right negative, Int.mul_zero]
      exact Int.mul_nonpos_of_nonneg_of_nonpos nonnegative negative
  rw [Int.mul_sub] at bound
  rw [Int.mul_comm threshold weight]
  omega

/-- A clipped-threshold upper bound for all capped weights. -/
theorem weighted_sum_le_threshold (entries : Entries) (cap threshold : Int)
    (weights : ∀ pair ∈ entries, 0 ≤ pair.1 ∧ pair.1 ≤ cap) :
    weightedSum entries ≤ threshold * mass entries + cap * positiveExcess threshold entries := by
  induction entries with
  | nil => simp [weightedSum, mass, positiveExcess]
  | cons pair tail ih =>
    rcases pair with ⟨weight, value⟩
    have bounds := weights (weight, value) (by simp)
    have step := term_bound cap threshold weight value bounds.1 bounds.2
    have rest := ih (fun pair member => weights pair (by simp [member]))
    simp only [weightedSum, mass, positiveExcess, Int.mul_add]
    omega

/-- Applying a nonnegative threshold also permits unused mass budget. -/
theorem budget_bound (entries : Entries) (cap threshold budget : Int)
    (weights : ∀ pair ∈ entries, 0 ≤ pair.1 ∧ pair.1 ≤ cap)
    (threshold_nonnegative : 0 ≤ threshold) (budget_bound : mass entries ≤ budget) :
    weightedSum entries ≤ threshold * budget + cap * positiveExcess threshold entries := by
  have selected := weighted_sum_le_threshold entries cap threshold weights
  have remaining := Int.mul_le_mul_of_nonneg_left budget_bound threshold_nonnegative
  omega

def valueSum : Entries → Int
  | [] => 0
  | (_, value) :: tail => value + valueSum tail

private theorem excess_of_upper (entries : Entries) (threshold : Int)
    (upper : ∀ pair ∈ entries, threshold ≤ pair.2) :
    positiveExcess threshold entries = valueSum entries - threshold * entries.length := by
  induction entries with
  | nil => simp [positiveExcess, valueSum]
  | cons pair tail ih =>
    rcases pair with ⟨weight, value⟩
    have point := upper (weight, value) (by simp)
    have rest := ih (fun pair member => upper pair (by simp [member]))
    have exceed : 0 ≤ value - threshold := by omega
    simp only [positiveExcess, valueSum, List.length_cons, Int.natCast_succ,
      Int.max_eq_left exceed, rest, Int.mul_add, Int.mul_one]
    omega

private theorem excess_of_lower_append (upper lower : Entries) (threshold : Int)
    (bounded : ∀ pair ∈ lower, pair.2 ≤ threshold) :
    positiveExcess threshold (upper ++ lower) = positiveExcess threshold upper := by
  have lower_zero : positiveExcess threshold lower = 0 := by
    induction lower with
    | nil => rfl
    | cons pair tail ih =>
      rcases pair with ⟨weight, value⟩
      have point := bounded (weight, value) (by simp)
      have rest := ih (fun pair member => bounded pair (by simp [member]))
      have noExcess : value - threshold ≤ 0 := by omega
      simp [positiveExcess, Int.max_eq_right noExcess, rest]
  induction upper with
  | nil => exact lower_zero
  | cons pair tail ih =>
    rcases pair with ⟨weight, value⟩
    simp [positiveExcess, ih]

/-- For a split of decreasing eigenvalues at threshold, bounded weights of
    mass at most cap * k + remainder give no more than the scaled top-k sum
    plus the remainder times threshold. Positive cap converts this formula
    into the linearly interpolated partial sum by dividing by cap. -/
theorem fractional_prefix_bound (upper lower : Entries) (cap threshold remainder : Int)
    (above : ∀ pair ∈ upper, threshold ≤ pair.2)
    (below : ∀ pair ∈ lower, pair.2 ≤ threshold)
    (weights : ∀ pair ∈ upper ++ lower, 0 ≤ pair.1 ∧ pair.1 ≤ cap)
    (threshold_nonnegative : 0 ≤ threshold)
    (mass_bound : mass (upper ++ lower) ≤ cap * upper.length + remainder) :
    weightedSum (upper ++ lower) ≤ cap * valueSum upper + remainder * threshold := by
  have h := budget_bound (upper ++ lower) cap threshold (cap * upper.length + remainder)
    weights threshold_nonnegative mass_bound
  rw [excess_of_lower_append upper lower threshold below, excess_of_upper upper threshold above,
    Int.mul_add, Int.mul_sub] at h
  have cancel : threshold * (cap * upper.length) = cap * (threshold * upper.length) := by
    rw [← Int.mul_assoc, Int.mul_comm threshold cap, Int.mul_assoc]
  rw [cancel, Int.mul_comm threshold remainder] at h
  omega

end LOCC.DetectorWeights
