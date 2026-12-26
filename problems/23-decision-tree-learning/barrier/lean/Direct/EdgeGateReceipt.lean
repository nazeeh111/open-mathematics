import Direct.EdgeGateActivate
import Direct.EdgeGateTrack

/-! Per-slot prices and actual block histories imply the leaf inequality. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

set_option exponentiation.threshold 1024
variable {Y : Type} {k b : Y → ℕ} {S : Finset Y}

theorem requests (h : ∀ i ∈ S, 2^(k i + 140) ≤ b i^512) :
    2^((∑ i ∈ S, k i) + 140*S.card) ≤ (∏ i ∈ S, b i)^512 := by
  have t := prod_le_prod (fun i _ => Nat.zero_le (2^(k i+140))) h
  rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm S.card,
    prod_pow] at t
  exact t

variable [DecidableEq Y] {N : Y → Finset Y} {A Z O : Finset Y} {e : ℕ}

/-- The payment rule is stated for individual strong requests.
Taking extra requests for irrelevant positions can only enlarge
the right hand side of the accounting inequality. -/
structure Receipt (N : Y → Finset Y) (A S Z O : Finset Y) (k b : Y → ℕ) (e : ℕ) :
    Prop where
  history : Ones N A O
  compulsory : forced N A O ⊆ Z ∪ S
  billed : e ≤ (∑ i ∈ S, k i) + S.card + 2*(Z.card+O.card)+A.card
  limit : ∀ i ∈ S, 2^(k i+140) ≤ b i^512

theorem Receipt.paid (r : Receipt N A S Z O k b e) :
    charged e (∏ i ∈ S, b i) S.card Z.card :=
  r.history.receipt r.compulsory r.billed (requests r.limit)

theorem Receipt.units (r : Receipt N A S Z O k b e) :
    e ≤ (∑ i ∈ S, k i) + 3*S.card + 4*Z.card := by
  have := r.history.finish r.compulsory
  have := r.billed
  omega

theorem Receipt.weight (r : Receipt N A S Z O k b e)
    {H : Finset Y} {m n : ℕ} {w : Y → ℕ} (walk : Track H b n w m Z.card)
    (inside : S ⊆ H) (called : ∀ i ∈ S, w i = 1)
    {q : ℕ} (bounded : q ≤ Z.card) :
    2^(S.card+q) * (m^4 * 2^(e/128)) ≤ n^4 :=
  dilute r.paid (walk.collect inside called) bounded

end Direct.GraphGate
