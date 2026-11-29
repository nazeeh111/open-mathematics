import Lean

namespace Golomb

def period (n : Nat) : Nat := 2^n - 1

abbrev Sequence (n : Nat) := Fin (2 ^ period n)

/-- The cyclic bit at position `i`, with little-endian encoding. -/
def cyclicBit (n : Nat) (s : Sequence n) (i : Nat) : Bool :=
  s.val.testBit (i % period n)

/-- The integer encoding of the length-`n` window starting at `i`. -/
def window (n : Nat) (s : Sequence n) (i : Nat) : Nat :=
  ((List.range n).filterMap fun j => if cyclicBit n s (i+j) then some (2^j) else none).sum

/-- Each nonzero word occurs once. The all-zero word occurs zero times. -/
def punctured (n : Nat) (s : Sequence n) : Bool :=
  (List.range (2^n)).all fun w =>
    ((List.range (period n)).filter fun i => window n s i == w).length ==
      (if w = 0 then 0 else 1)

/-- The signed periodic autocorrelation with 0 mapped to +1 and 1 to -1. -/
def correlation (n : Nat) (s : Sequence n) (k : Nat) : Int :=
  ((List.range (period n)).map fun i =>
    if cyclicBit n s i == cyclicBit n s (i+k) then (1 : Int) else -1).sum

def ideal (n : Nat) (s : Sequence n) : Bool :=
  (List.range (period n)).all fun k => k == 0 || correlation n s k == -1

/-- The number of positions where the cycle and its shift disagree. -/
def hammingDistance (n : Nat) (s : Sequence n) (k : Nat) : Nat :=
  ((List.range (period n)).filter fun i =>
    !(cyclicBit n s i == cyclicBit n s (i+k))).length

private theorem signed_sum_eq_length_sub_twice (xs : List α) (equal : α → Bool) :
    ((xs.map fun x => if equal x then (1 : Int) else -1).sum) =
      (xs.length : Int) - 2 * ((xs.filter fun x => !equal x).length : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases eq : equal x <;> simp [eq, ih] <;> omega

theorem correlation_eq_period_sub_twice_distance (n : Nat) (s : Sequence n) (k : Nat) :
    correlation n s k = (period n : Int) - 2 * (hammingDistance n s k : Int) := by
  unfold correlation hammingDistance
  rw [signed_sum_eq_length_sub_twice, List.length_range]

/-- For positive n, ideal autocorrelation is equivalent to constant cyclic Hamming distance. -/
theorem ideal_iff_distance (m : Nat) (s : Sequence (m+1)) :
    ideal (m+1) s = true ↔
      ∀ k : Nat, 0 < k → k < period (m+1) →
        hammingDistance (m+1) s k = 2^m := by
  unfold ideal
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  have distance (k : Nat) :
      correlation (m+1) s k = -1 ↔ hammingDistance (m+1) s k = 2^m := by
    rw [correlation_eq_period_sub_twice_distance]
    have powerPositive : 0 < 2^m := Nat.pow_pos (by decide)
    unfold period
    rw [Nat.pow_succ']
    omega
  constructor
  · intro h k positive within
    rcases h k within with zero | corr
    · omega
    · exact (distance k).mp corr
  · intro h k within
    by_cases zero : k = 0
    · exact Or.inl zero
    · exact Or.inr ((distance k).mpr (h k (by omega) within))

/-- An n-tap homogeneous recurrence over F₂. Bit j of taps selects position i+j. -/
def recurrence (n : Nat) (s : Sequence n) (taps : Nat) : Bool :=
  (List.range (period n)).all fun i =>
    cyclicBit n s (i+n) ==
      ((List.range n).foldl (fun acc j =>
        Bool.xor acc (taps.testBit j && cyclicBit n s (i+j))) false)

def hasRecurrence (n : Nat) (s : Sequence n) : Bool :=
  (List.range (2^n)).any (recurrence n s)

/-- Punctured de Bruijn windows already give the maximal nonzero-state period. -/
def SpanN : Prop :=
  ∀ n : Nat, 1 ≤ n → ∀ s : Sequence n,
    punctured n s = true → ideal n s = true → hasRecurrence n s = true

def bounded (n : Nat) : Prop :=
  ∀ s : Sequence n,
    punctured n s = true → ideal n s = true → hasRecurrence n s = true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem spanN_three : bounded 3 := by
  unfold bounded
  decide

theorem spanN_one : bounded 1 := by
  unfold bounded
  decide

theorem spanN_two : bounded 2 := by
  unfold bounded
  decide

theorem spanN_up_to_three (n : Nat) (positive : 1 ≤ n) (small : n ≤ 3) :
    bounded n := by
  have cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl
  · exact spanN_one
  · exact spanN_two
  · exact spanN_three

end Golomb
