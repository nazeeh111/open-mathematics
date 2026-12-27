import Direct.RelayTicket

/-! Geometric sum and explicit constants with a single cutoff. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {q r A B N d n C m : ℕ}

def stage (r B : ℕ) :=
  B*2^r*(1+2^r*B*2^r)*(r+1+2)

def locate (r N B : ℕ) :=
  max ((2^r+1)*B*2^r*(r+1+2)) (2^r*(1+N*(r+1)))

def scale (r N B : ℕ) :=
  2*(2*(2*stage r B+locate r N B)+r+1)

/-- Sum over doubling rounds 1,2,...,2^n. -/
theorem geometric_sum (n A : ℕ) :
    (∑ i ∈ range (n+1), A*2^i) ≤ 2*A*2^n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have e : 2*A*2^n + A*(2^n*2) = 2*A*(2^n*2) := by ring
    exact (Nat.add_le_add_right ih _).trans_eq e

theorem ledger {s z t f : ℕ}
    (stages : s ≤ ∑ i ∈ range (n+1), stage r B*2^i)
    (location : z ≤ locate r N B*2^n) (end_cost : t ≤ d+r)
    (small : 2^n ≤ 2*d) (positive : 1 ≤ d)
    (defn : f = 2*(2*stage r B+locate r N B)+r+1) :
    s+z+t ≤ f*d := by
  have e := (Nat.add_le_add (stages.trans (geometric_sum n _)) location)
  rw [← Nat.add_mul] at e
  have j := e.trans (Nat.mul_le_mul_left _ small)
  have l : r ≤ r*d := Nat.le_mul_of_pos_right _ positive
  have m : (2*stage r B+locate r N B)*(2*d)+d+r*d = f*d := by rw [defn];ring
  omega

theorem constants_three : stage 3 2 = 12384 ∧ locate 3 2 2 = 864 ∧
    scale 3 2 2 = 102536 := by decide

end Direct.Relay
