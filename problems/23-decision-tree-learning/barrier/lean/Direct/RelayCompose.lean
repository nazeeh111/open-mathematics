import Direct.RelaySpare

/-! Composition including the first failed pin and arbitrary scale. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} {V H P L t extra : ℕ} {S : Finset I} {K v B : I → ℕ}

theorem compose (parent : V^9 ≤ H)
    (products : P = ∏ i ∈ S, v i) (pos : 0 < P)
    (fees : ∀ i ∈ S, 2^(K i+6*L) ≤ B i^L)
    (vol : ∀ i ∈ S, B i ≤ 4*v i^9)
    (limit : P ≤ V) (choice : 2*P ≤ V ∨ 2 ≤ S.card)
    (loss : 2^t * P^L ≤ (2*V)^L) (first : extra ≤ L) :
    2^((∑ i ∈ S, K i)+t+extra+6*L) ≤ H^L := by
  have agg := add_fees S K v (fun i h => lift_fee (fees i h) (vol i h))
  rw [← products] at agg
  have ok := save limit choice agg loss pos
  calc
    _ ≤ 2^((∑ i ∈ S, K i)+t+7*L) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ V^(9*L) := ok
    _ ≤ H^L := by rw [pow_mul]; exact Nat.pow_le_pow_left parent _

end Direct.Relay
