import Direct.PilotSpare
import Direct.PilotChild

/-! A path with any number of child plans and the root fee. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

variable {I : Type} {V H P d t extra : ℕ} {S : Finset I} {K v B : I → ℕ}

/-- Composition for a nonexceptional path. The final 'extra' allows
for the failed test of an enabling region. -/
theorem usual (parent : V^9 ≤ H)
    (products : P = ∏ i ∈ S, v i)
    (fees : ∀ i ∈ S, 2^(K i+108) ≤ B i^18)
    (volume : ∀ i ∈ S, B i ≤ 4*v i^9)
    (limit : P ≤ V) (choice : 2*P ≤ V ∨ 2 ≤ S.card)
    (bet : 2^d*P ≤ 2*V)
    (loss : t ≤ 18*d) (first : extra ≤ 18) :
    2^((∑ i ∈ S, K i)+t+extra+108) ≤ H^18 := by
  have agg := roll S K v (fun i h => child (fees i h) (volume i h))
  rw [← products] at agg
  have ok := spare limit choice agg bet loss
  calc
    _ ≤ 2^((∑ i ∈ S, K i)+t+126) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ V^162 := ok
    _ ≤ H^18 := by
      have l := Nat.pow_le_pow_left parent 18
      rw [← pow_mul] at l
      exact l

theorem unique_case {k b : ℕ} (h : 2^(k+108) ≤ b^18)
    (volume : 2*b ≤ H) (bet : 2^d*P ≤ 2*V)
    (large : V < 2*P) (cost : t ≤ 18*d) :
    2^(k+t+108) ≤ H^18 := by
  have m := exceptional bet large
  exact gain h volume (by omega)

/-- If B ≤ 4V^9 and 2V ≤ s then the certified root fee is below
the learner's cutoff, for any integer upper bound on log₂ s. -/
theorem root_fee {k r : ℕ} (fee : 2^(k+108) ≤ H^18)
    (cap : H ≤ 4*V^9) (below : V ≤ 2^r) : k ≤ 162*r := by
  have a := (child fee cap).trans (Nat.pow_le_pow_left below 162)
  rw [← pow_mul, mul_comm r] at a
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  omega

end Direct.Pilot
