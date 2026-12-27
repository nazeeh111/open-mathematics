import Direct.RelayLive

/-! Three resumed comparisons and a terminal plan. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {X I : Type} [DecidableEq X]
  {T : Test X} {C : X → Bool} {w : X → ℕ} {P V d t : ℕ}
  {A : Finset I} {x K : I → X → Bool} {J : I → Finset X} {b : I → ℕ}

/-- Only the final state of each resumed simulation is needed.
The maximizing support may be different at every step. -/
theorem four (few : A.card ≤ 3)
    (ref : live T C w V) (pos : ∀ i, 1 ≤ w i)
    (open_run : ∀ i ∈ A, T.query (K i) (x i) ≠ none)
    (completed : ∀ i ∈ A, T.earns C (K i) (x i) (J i))
    (price : ∀ i ∈ A, P ≤ ∏ j ∈ J i, w j)
    (loss : ∀ i ∈ A, b i ≤ T.paid C (K i) (x i)+1)
    (log : V < 2^d*P) (terminal : t ≤ d) :
    (∑ i ∈ A, b i) + t ≤ 4*d := by
  have e : ∀ i ∈ A, b i ≤ d := by
    intro i m
    exact (loss i m).trans (last_probe ref pos (open_run i m)
      (completed i m) (price i m) log le_rfl)
  have h := sum_le_sum e
  rw [sum_const,smul_eq_mul] at h
  have a := h.trans (Nat.mul_le_mul_right d few)
  omega

omit [DecidableEq X] in
theorem four_power {m : ℕ} (bound : m ≤ 4*d)
    (price : 2^d*P ≤ 2*V) : 2^m * P^4 ≤ (2*V)^4 := by
  have u := Nat.pow_le_pow_left price 4
  rw [mul_pow,← pow_mul,mul_comm d] at u
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bound)).trans u

end Direct.Relay
