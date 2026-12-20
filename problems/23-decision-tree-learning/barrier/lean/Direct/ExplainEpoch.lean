import Direct.ExplainPrice

/-! A block of rounds halves the expected residual degree. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K]
  {p : Finset I → Finset J → K} {S : Finset I} {d : ℕ}

/-- One epoch in expectation form. The fuel is a deterministic upper
bound on the number of rounds still available. -/
def epoch (a : Depth I) (p : Finset I → Finset J → K) (d : ℕ)
    (F : Finset I → ℚ) : ℕ → ℕ → Finset I → ℚ
  | 0, _, S => F S
  | _+1, 0, S => F S
  | n+1, x+1, S => round a p (epoch a p d F n (x+1-2^S.card)) d S

variable [DecidableEq J]

theorem epoch_bound (a : Depth I) (ok : live p S) (low : totalBelow (d+1) p)
    {F : Finset I → ℚ} {c : ℚ}
    (bound : ∀ U, live p U → c * F U ≤ remain p U)
    {n x : ℕ} (fuel : x ≤ n) :
    multiplier d x * (c * epoch a p d F n x S) ≤ budget d * remain p S := by
  induction n generalizing x S with
  | zero =>
    have e : x = 0 := by omega
    rw [e,epoch,multiplier,Nat.cast_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (bound S ok) (budget_pos d).le
  | succ n ih =>
    cases x with
    | zero =>
      rw [epoch,multiplier,Nat.cast_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (bound S ok) (budget_pos d).le
    | succ x =>
      let y := x+1-2^S.card
      have small : y ≤ n := by
        have := Nat.two_pow_pos S.card
        unfold y
        omega
      have future (U) (h : live p U) :
          multiplier d y * (c * epoch a p d F n y U) ≤ budget d * remain p U :=
        ih h small
      have avg := round_mono a d future ok
      simp only [round_scale] at avg
      rw [epoch]
      exact account (budget_pos d) (factor_bound _ _) (by unfold price; positivity)
        (factor_step I S d (x+1)) ((budget_pos d).trans_le (factor_bound d y))
        (by unfold remain; positivity) (drift a ok low) avg

theorem halves (a : Depth I) (ok : live p S) (low : totalBelow (d+1) p)
    {F : Finset I → ℚ} {c : ℚ}
    (bound : ∀ U, live p U → c * F U ≤ remain p U) :
    (2*c) * epoch a p d F (quota d) (quota d) S ≤ remain p S := by
  have le := epoch_bound a ok low bound (le_refl (quota d))
  rw [multiplier,nat_budget] at le
  apply le_of_mul_le_mul_left _ (budget_pos d)
  linarith only [le]

end Walk

end Direct.Explain
