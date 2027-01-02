import Direct.SectionPriceRate
import Direct.SectionPriceSample

/-!
# Listing switches after an unknown bounded overwrite

At most `ℓ` prescribed overwrites and a switch of width at most `b` require
at most `2 * ℓ + b` fixed mask bits. The input to the list procedure is
only the target and the public budgets. It never receives the prescribed
positions, overwrite word, or switch.

The proof estimates both the weighted activity and the fraction of masks
meeting the requirements. Low activity can contribute at most half the
activity threshold times that latter fraction.
-/

open Finset UniformBarrier Direct.Section.Splice Direct.Repetition.Prune Direct.Repetition.Cut
open Direct.Fit
namespace Direct.Section.Price

variable {I J : Type} [DecidableEq I] [Fintype J]
    {W : J → Input (I ⊕ I)} {L : Event I → Finset (Finset I)}
    {A B : Finset I} {w : Input I} {f : Event I}
    {b ℓ d : ℕ} {τ δ : ℚ}

def cutoff (b ℓ : ℕ) (τ : ℚ) : ℚ := τ / (4 * 2 ^ (2 * ℓ + b))

theorem cutoff_pos (b ℓ : ℕ) (pos : 0 < τ) : 0 < cutoff b ℓ τ := by
  unfold cutoff
  positivity

/-- Run the single-face procedure on each sampled mask and filter by frequency. -/
def masked_list (W : J → Input (I ⊕ I)) (L : Event I → Finset (Finset I))
    (b ℓ : ℕ) (τ : ℚ) (f : Event I) : Finset (Finset I) :=
  popular (fun j => L (masked f (W j))) (cutoff b ℓ τ)

theorem masked_list_bound [Nonempty J] {C : ℚ} (pos : 0 < τ)
    (cap : ∀ j, ((L (masked f (W j))).card : ℚ) ≤ C) (b ℓ : ℕ) :
    ((masked_list W L b ℓ τ f).card : ℚ) ≤ C / cutoff b ℓ τ :=
  (le_div_iff₀ (cutoff_pos b ℓ pos)).mpr (popular_bound cap _)

theorem masked_list_size (bound : ∀ z S, S ∈ L (masked f z) → S.Nonempty ∧ S.card ≤ b)
    (h : B ∈ masked_list W L b ℓ τ f) : B.Nonempty ∧ B.card ≤ b := by
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (mem_filter.mp h).1
  exact bound (W j) B hj

variable [Fintype I]

theorem score_le_frequency (W : J → Input (I ⊕ I)) (pos : 0 < τ)
    (disj : Disjoint A B) (sw : Switch (fun y => f (splice A w y)) B)
    (used : ∀ i ∈ B, Essential (fun y => f (splice A w y)) i)
    (accept : ∀ z, Switch (masked f z) B → (∀ i ∈ B, Essential (masked f z) i) →
      τ / 2 ≤ activity (masked f z) B → B ∈ L (masked f z)) :
    empirical W (score f A B w) ≤ fraction (fun j => L (masked f (W j))) B +
      empirical W (mark A B w) * (τ / 2) := by
  have half : 0 < τ / 2 := by positivity
  have each (z : Input (I ⊕ I)) :
      score f A B w z ≤ (if B ∈ L (masked f z) then 1 else 0) + mark A B w z * (τ / 2) := by
    by_cases req : z ∈ required A B w
    · rw [score, mark, if_pos req, one_mul, one_mul]
      by_cases live : τ / 2 ≤ activity (masked f z) B
      · have found := accept z (masked_switch disj req sw)
          (masked_essential disj req sw used (half.trans_le live)) live
        rw [if_pos found]
        exact (activity_le_one _ _).trans (le_add_of_nonneg_right half.le)
      · exact (le_of_not_ge live).trans (le_add_of_nonneg_left (by split <;> norm_num))
    · rw [score, mark, if_neg req, zero_mul, zero_mul, add_zero]
      split <;> norm_num
  rw [empirical, fraction, empirical, div_mul_eq_mul_div, ← add_div, sum_mul,
    ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => each (W j)) (Nat.cast_nonneg _)

theorem cutoff_lower (pins : A.card ≤ ℓ) (size : B.card ≤ b)
    (pos : 0 < τ) (w : Input I) :
    2 * cutoff b ℓ τ ≤ avg (mark A B w) * (τ / 2) := by
  rw [mark_avg]
  calc
    _ = (1 / (2 : ℚ) ^ (2 * ℓ + b)) * (τ / 2) := by unfold cutoff; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (coordinates_le pins size))) (by positivity)

/-- Simultaneous recovery for all choices of the hidden exterior overwrite.
The single-face procedure need only succeed at half the original activity. -/
theorem masked_list_mem {t : DT I} (reg : Regular W δ)
    (up : Monotone t.run) (shallow : depth t ≤ d)
    (pos : 0 < τ) (precision : (((2 * ℓ + b + 3 ^ d : ℕ) : ℚ)^2 + 1) * δ ≤ cutoff b ℓ τ)
    (pins : A.card ≤ ℓ) (size : B.card ≤ b) (disj : Disjoint A B)
    (sw : Switch (fun y => t.run (splice A w y)) B)
    (used : ∀ i ∈ B, Essential (fun y => t.run (splice A w y)) i)
    (active : τ ≤ activity (fun y => t.run (splice A w y)) B)
    (accept : ∀ z, Switch (masked t.run z) B → (∀ i ∈ B, Essential (masked t.run z) i) →
      τ / 2 ≤ activity (masked t.run z) B → B ∈ L (masked t.run z)) :
    B ∈ masked_list W L b ℓ τ t.run := by
  apply (mem_popular (cutoff_pos b ℓ pos)).mpr
  have mean := score_error reg up shallow pins size w
  rw [score_avg t.run disj w] at mean
  have freq := score_le_frequency W pos disj sw used accept
  have loss : empirical W (mark A B w) * (τ / 2) ≤ avg (mark A B w) * (τ / 2) + δ := by
    have cap : τ / 2 ≤ 1 := by linarith only [active, activity_le_one (fun y => t.run (splice A w y)) B]
    have h := mul_le_mul_of_nonneg_right (required_error reg A B w)
      (show 0 ≤ τ / 2 by positivity)
    rw [add_mul] at h
    exact h.trans (add_le_add_left (mul_le_of_le_one_right reg.nonneg cap) _)
  have lower := mul_le_mul_of_nonneg_left active
    (show 0 ≤ avg (mark A B w) by rw [mark_avg]; positivity)
  have price := cutoff_lower pins size pos w
  linarith only [precision, mean, freq, loss, lower, price]

end Direct.Section.Price
