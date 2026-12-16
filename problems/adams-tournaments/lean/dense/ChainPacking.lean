import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite inequalities for moving chain letters.  These do not encode the
relocation of words on a cycle.  In particular, the input and recovery
estimates used in the final numerical implication are explicit hypotheses.
-/
namespace Adam.Dense
open Finset

/-- If at most 2 D s occurrences have span at most s, the sorted spans,
indexed from zero, satisfy the displayed hypothesis. -/
theorem sorted_spans (D : ℝ) (a : ℕ → ℝ) (k : ℕ)
    (hrank : ∀ i < k, (i : ℝ) + 1 ≤ 2 * D * a i) :
    (k : ℝ)^2 + k ≤ 4 * D * ∑ i ∈ range k, a i := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h := ih (fun i hi => hrank i (Nat.lt_succ_of_lt hi))
      have u := hrank k (Nat.lt_succ_self k)
      rw [sum_range_succ, Nat.cast_succ]
      linarith

/-- A weighted sum over nonempty subsets after expansion of the product.
Here N is the number of retained letters, with distances in increasing
order.  The lower bound on each weight includes the factor 1/2. -/
theorem subset_price (M l : ℝ) (N : ℕ) (w : ℕ → ℝ)
    (hm : 1 ≤ M) (hn : l ≤ 9 * N)
    (hw : ∀ i < N, 0 ≤ w i ∧ 1 ≤ (5*M + 1 + i) * w i) :
    l ≤ 54 * M * ((∏ i ∈ range N, (1 + w i)) - 1) := by
  have price (n : ℕ) (h : n ≤ N) :
      5*M + 1 + n ≤ (5*M + 1) * ∏ i ∈ range n, (1 + w i) := by
    induction n with
    | zero => simp
    | succ n ih =>
        have step := hw n h
        have t := mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le h))
          (add_nonneg zero_le_one step.1)
        rw [mul_assoc] at t
        rw [prod_range_succ, Nat.cast_succ]
        linarith [step.2]
  have b := price N (le_refl _)
  have one : 1 ≤ ∏ i ∈ range N, (1 + w i) := by
    by_contra h
    have h' := mul_lt_mul_of_pos_left (lt_of_not_ge h)
      (show 0 < 5*M + 1 by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have t := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr one)
  linarith

/-- Passing from ordinary backward crossings to all crossings in one
order.  S is the sum of ordinary backward spans in this order. -/
theorem crossing_square (p g R D S : ℝ) (hg : 0 ≤ g)
    (hle : g ≤ p) (he : p - g ≤ 2 * R) (hr : g^2 ≤ 4 * D * S) :
    p * (p + R + 1) ≤ 4 * D * S + 5 * (R + 1) * p := by
  have hp : 0 ≤ p := hg.trans hle
  have h := mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp)
  linarith [sq_nonneg (p-g)]

/-- Weighted addition of the short and long slot contributions when
all pivot incidences agree with the order.  The transfer cost uses
both contributions. -/
theorem slot_sum (p t Z short long : ℝ)
    (small : 3*short ≤ 9*p*Z*t + (short+long))
    (large : long ≤ 3*p*Z*(p-t)) :
    2*(short+long) ≤ 9*p^2*Z := by
  linarith

/-- Consolidate the four aggregate bounds.  L is positive in the
application, since every cut of a strong tournament meets a cycle. -/
theorem transfer_sum (D R L Qb Qg S P : ℝ)
    (hd : 0 ≤ D) (hr : 0 ≤ R) (hl : 0 < L) (hs : 0 ≤ S)
    (small : 4096 * D * (1+R) ≤ 1)
    (bad : (4096-4)*Qb ≤ 12*L + 2*Qg)
    (ordinary : Qg ≤ D*S)
    (recovery : S ≤ 204 * P + 32 * D * S)
    (spans : P ≤ 4 * D * S + 5 * (R+1) * L) :
    Qg + Qb < L := by
  have slope : 4096 * D ≤ 1 := by linarith [mul_nonneg hd hr]
  have bound : S ≤ 1300 * (R+1) * L := by
    linarith [mul_le_mul_of_nonneg_right slope hs]
  have q : 4096 * Qg ≤ 1300 * L := by
    linarith [mul_le_mul_of_nonneg_left bound hd, mul_le_mul_of_nonneg_right small hl.le]
  linarith

end Adam.Dense
