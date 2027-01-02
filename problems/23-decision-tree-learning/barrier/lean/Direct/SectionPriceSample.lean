import Direct.SectionPriceObserve

/-!
# Estimating the mask statistic with one deterministic sample

For every fixed completion the two guarded trees have small disagreement
error by subcube discrepancy. Averaging over completions costs no further
factor. The requirement indicator itself is a single subcube.
-/

open Finset UniformBarrier Direct.Section.Splice Direct.Repetition.Prune Direct.Repetition.Cut
open Direct.Fit
namespace Direct.Section.Price

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] {A B : Finset I}
    {w : Input I} {W : J → Input (I ⊕ I)} {t : DT I} {δ : ℚ} {ℓ b d : ℕ}

def signal (f : Event I) (A B : Finset I) (w x : Input I) (z : Input (I ⊕ I)) :=
  mark A B w z * activeBit (masked f z) B x

theorem empirical_score (W : J → Input (I ⊕ I)) (f : Event I) (A B : Finset I) (w : Input I) :
    empirical W (score f A B w) =
      avg (fun x => empirical W (signal f A B w x)) := by
  simp only [score, signal, empirical, activity_avg, avg, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  ring

theorem required_error (reg : Regular W δ) (A B : Finset I) (w : Input I) :
    empirical W (mark A B w) ≤ avg (mark A B w) + δ := by
  have h : |empirical W (mark A B w) - avg (mark A B w)| ≤ δ :=
    reg.cell _ _ (required_cell A B w)
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

theorem signal_error (reg : Regular W δ) (up : Monotone t.run) (shallow : depth t ≤ d)
    (pins : A.card ≤ ℓ) (size : B.card ≤ b) (w x : Input I) :
    avg (signal t.run A B w x) ≤ empirical W (signal t.run A B w x) +
      ((2 * ℓ + b + 3 ^ d : ℕ) : ℚ)^2 * δ := by
  let a := endpointTree t A B w x false
  let b' := endpointTree t A B w x true
  have cmp := reg.disagree_le a b'
  have eq : (fun z => disagree (a.run z) (b'.run z)) = signal t.run A B w x :=
    funext (endpoints_disagree t up A B w x)
  rw [dist, eq] at cmp
  have cap : (a.leaves : ℚ) * b'.leaves ≤ ((2 * ℓ + b + 3 ^ d : ℕ) : ℚ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (endpointTree_leaves pins size shallow w x false)
      (endpointTree_leaves pins size shallow w x true)
  have h := (abs_le.mp (cmp.trans (mul_le_mul_of_nonneg_right cap reg.nonneg))).1
  linarith only [h]

theorem score_error (reg : Regular W δ) (up : Monotone t.run) (shallow : depth t ≤ d)
    (pins : A.card ≤ ℓ) (size : B.card ≤ b) (w : Input I) :
    avg (score t.run A B w) ≤ empirical W (score t.run A B w) +
      ((2 * ℓ + b + 3 ^ d : ℕ) : ℚ)^2 * δ := by
  have h := avg_mono (signal_error reg up shallow pins size w)
  have constant (c : ℚ) : avg (fun _ : Input I => c) = c := by
    rw [avg, sum_const, nsmul_eq_mul, card_univ, mul_comm, mul_div_cancel_right₀ _ (volume_pos I).ne']
  rw [avg_add, constant, ← empirical_score] at h
  rw [show avg (score t.run A B w) =
    empirical (fun z : Input (I ⊕ I) => z) (score t.run A B w) from rfl, empirical_score]
  exact h

end Direct.Section.Price
