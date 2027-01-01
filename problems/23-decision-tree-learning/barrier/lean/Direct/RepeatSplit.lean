import Direct.RepeatContracts

/-!
# Splitting a class by the next symbol

The price change at a positive row is the expected logarithm of a load
ratio. The row estimate bounds this by a length term and a correction.
Summing over symbols, the ratio inequality on each slice makes the
total correction nonpositive. No normalization of the masses is needed.
-/

open Finset Real
noncomputable section
namespace Direct.Repetition.Lists

namespace SplitProof

/-- The nonnegative term in the row estimate before subtracting one.
Here `w` is the mass of one class and `v` the mass before splitting. -/
def charge {I : Type} [DecidableEq I] [Fintype I]
    (p w v : Finset I → ℝ) (s : Finset I) : ℝ :=
  ∑ y, keep s y * (code p y * (load v y s / load w y s))

variable (I : Type) [DecidableEq I] [Fintype I]

theorem code_sum (law : Laws I) (J : Type) [Fintype J] (p : J → Finset I → ℝ)
    (hp : ∀ x, (∑ j, p j x) ≤ 1) (y : Finset I) :
    (∑ j, code (p j) y) ≤ 1 := by
  unfold code
  rw [sum_comm, ← law.thin_sum y]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (law.thin_nonneg y x) (hp x)

/-- On every slice the symbol probabilities sum to at most one, so all
symbols together use at most the original mass. -/
theorem charge_sum (law : Laws I) (sl : Slices I) (J : Type) [Fintype J]
    (p w : J → Finset I → ℝ) (v : Finset I → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (hp1 : ∀ x, (∑ j, p j x) ≤ 1)
    (hw : ∀ j s, 0 ≤ w j s) (hv : ∀ s, 0 ≤ v s) :
    (∑ j, ∑ s, w j s * charge (p j) (w j) v s) ≤ ∑ s, v s := by
  calc
    _ ≤ ∑ j, ∑ y, code (p j) y * ∑ u, load v y u := by
      refine sum_le_sum fun j _ => ?_
      calc
        _ = ∑ y, code (p j) y * ∑ s, w j s * keep s y * (load v y s / load (w j) y s) := by
          simp only [charge, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => ?_
          ac_rfl
        _ ≤ _ := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (sl.ratio_sum v (w j) hv (hw j) y) ?_
          exact sum_nonneg fun x _ => mul_nonneg (law.thin_nonneg y x) (hp j x)
    _ ≤ ∑ y, ∑ u, load v y u := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_mul]
      exact mul_le_of_le_one_left (sum_nonneg fun u _ => sl.nonneg v hv y u)
        (code_sum I law J p hp1 y)
    _ = _ := sl.total v hv

/-- Only subsets of the source contribute. On them both loads are
positive, so the logarithm of their quotient is a difference. -/
theorem price_diff (sl : Slices I) (w v : Finset I → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hv : ∀ s, 0 ≤ v s) (s : Finset I)
    (hs : 0 < w s) (hvs : 0 < v s) :
    price (load w) s - price (load v) s =
      losses s (fun y => load v y s / load w y s) := by
  unfold price losses
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ⊆ s
  · rw [log_div (sl.pos v hv s hvs y s hy Subset.rfl).ne'
      (sl.pos w hw s hs y s hy Subset.rfl).ne', ← mul_sub, sub_sub_sub_cancel_left]
  · simp [keep, hy]

/-- The lower bound on the probability of a symbol controls its log
loss. Keep the mass on the left to cancel the summed charges later. -/
theorem row_price (sl : Slices I) (row : RowBound I) (p w v : Finset I → ℝ) (l : ℕ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hw : ∀ s, 0 ≤ w s) (hv : ∀ s, 0 ≤ v s) (s : Finset I)
    (hwv : w s ≤ v s) (hlen : 0 < w s → 1 ≤ (2 : ℝ)^l * avg s p) :
    w s * price (load w) s + w s ≤
      w s * (price (load v) s + 2 * (l : ℝ) * log 2) + w s * charge p w v s := by
  rcases (hw s).eq_or_lt with h0 | hs
  · simp [← h0]
  have hvs := hs.trans_le hwv
  have h2 : 0 < (2 : ℝ)^l := pow_pos zero_lt_two _
  have ha := pos_of_mul_pos_right (zero_lt_one.trans_le (hlen hs)) h2.le
  have hl := log_nonneg (hlen hs)
  rw [log_mul h2.ne' ha.ne', log_pow] at hl
  have hr := row s p _ hp hp1 (sl.regular v w hv hw s hvs hs) ha
  rw [← price_diff I sl w v hw hv s hs hvs] at hr
  change 2 * log (avg s p) + (price (load w) s - price (load v) s) ≤ charge p w v s - 1 at hr
  calc
    _ = w s * (price (load w) s + 1) := by rw [mul_add, mul_one]
    _ ≤ w s * (price (load v) s + 2 * (l : ℝ) * log 2 + charge p w v s) :=
      mul_le_mul_of_nonneg_left (by linarith only [hr, hl]) hs.le
    _ = _ := mul_add _ _ _

end SplitProof

open SplitProof

variable (I : Type) [DecidableEq I] [Fintype I]

/-- Splitting by one symbol increases the total cost by at most twice
its length in nats times the total mass. -/
theorem split_cost (law : Laws I) (sl : Slices I) (row : RowBound I) : SplitBound I := by
  intro J _ p w l hp hp1 hw hlen
  let v (s : Finset I) := ∑ j, w j s
  have hv (s : Finset I) : 0 ≤ v s := sum_nonneg fun j _ => hw j s
  have hple (j : J) (x : Finset I) : p j x ≤ 1 :=
    (single_le_sum (fun i _ => hp i x) (mem_univ j)).trans (hp1 x)
  have hwle (j : J) (s : Finset I) : w j s ≤ v s :=
    single_le_sum (fun i _ => hw i s) (mem_univ j)
  have hrow (j : J) (s : Finset I) :=
    row_price I sl row (p j) (w j) v l (hp j) (hple j) (hw j) hv s (hwle j s) (hlen j s)
  have hsum := sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun s _ => hrow j s
  have collect (b : ℝ) :
      (∑ j, ∑ s, w j s * (price (load v) s + b)) = cost v + b * ∑ s, v s := by
    unfold cost
    rw [sum_comm, mul_comm b, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul, ← mul_add]
  simp only [sum_add_distrib] at hsum
  rw [sum_comm (f := w), collect] at hsum
  exact le_of_add_le_add_right (hsum.trans (add_le_add le_rfl
    (charge_sum I law sl J p w v hp hp1 hw hv)))

end Direct.Repetition.Lists
