import Direct.RelayCandidate

/-! Summation over an arbitrary number of geometric trials. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {q r A B N d n C m : ℕ}

def trial (r B : ℕ) :=
  (r+1)*B*2^r * (1+B*2^r)*(gap r+2)

def finish (r N B : ℕ) :=
  max ((2^r+1)*B*2^r*(gap r+2)) (2^r*(1+N*gap r))

def factor (r N B : ℕ) :=
  2*(2*(2*trial r B+finish r N B)+r+1)

/-- Sum over doubling rounds 1,2,...,2^n. -/
theorem rounds (n A : ℕ) :
    (∑ i ∈ range (n+1), A*2^i) ≤ 2*A*2^n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have e : 2*A*2^n + A*(2^n*2) = 2*A*(2^n*2) := by ring
    exact (Nat.add_le_add_right ih _).trans_eq e

theorem total_cost {s z t f : ℕ}
    (stages : s ≤ ∑ i ∈ range (n+1), trial r B*2^i)
    (location : z ≤ finish r N B*2^n) (end_cost : t ≤ d+r)
    (small : 2^n ≤ 2*d) (positive : 1 ≤ d)
    (defn : f = 2*(2*trial r B+finish r N B)+r+1) :
    s+z+t ≤ f*d := by
  have e := (Nat.add_le_add (stages.trans (rounds n _)) location)
  rw [← Nat.add_mul] at e
  have j := e.trans (Nat.mul_le_mul_left _ small)
  have l : r ≤ r*d := Nat.le_mul_of_pos_right _ positive
  have m : (2*trial r B+finish r N B)*(2*d)+d+r*d = f*d := by rw [defn];ring
  omega

end Direct.Relay
