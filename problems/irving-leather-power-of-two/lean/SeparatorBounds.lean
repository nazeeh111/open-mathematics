import SeparatorIdeals
import Mathlib.Tactic.NormNum

/-! Charging a baseline in the last comparison, and scalar estimates
for the sides with at most two idle lines. No finite table or sharp
comparison is an axiom of this module. -/

namespace IrvingLeather.Separator
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

/-- A baseline charge for all earlier choices and detailed additional
charges only on proper idle subsets. -/
theorem baseline {U : Type} [Fintype U] (top : U)
    (P F C E : U → ℚ) (bound : ℚ)
    (hp : ∀ u, 0 ≤ P u) (hc : ∀ u ≠ top, P u ≤ C u)
    (hf : ∀ u, F u ≤ E u) (h0 : 0 ≤ E top)
    (hb : ∑ u, P u ≤ bound) :
    ∑ u, P u * F u ≤ bound * E top +
        ∑ u ∈ univ.erase top, C u * max 0 (E u - E top) := by
  have eq : ∑ u, P u * F u =
      (∑ u, P u) * E top + ∑ u, P u * (F u - E top) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [eq]
  have ht := mul_nonpos_of_nonneg_of_nonpos (hp top) (sub_nonpos.mpr (hf top))
  refine add_le_add (mul_le_mul_of_nonneg_right hb h0) ?_
  rw [← add_sum_erase _ _ (mem_univ top)]
  refine le_trans (add_le_of_nonpos_left ht) ?_
  refine sum_le_sum fun u hu => ?_
  have ne := (mem_erase.mp hu).1
  exact (mul_le_mul_of_nonneg_left
    (le_max_of_le_right (sub_le_sub_right (hf u) (E top))) (hp u)).trans
      (mul_le_mul_of_nonneg_right (hc u ne) (le_max_left _ _))

def loss (j : ℚ) := 268^2 - (248^2 + j^2)/2

theorem partial_loss {j : ℚ} (x : 0 ≤ j) (y : j ≤ 248) :
    10320 ≤ loss j := by
  unfold loss
  linarith only [mul_nonneg (sub_nonneg.mpr y) (add_nonneg x (by norm_num : (0:ℚ) ≤ 248))]

theorem one_idle {n q u v : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (uu : u ≤ 248) (vv : v ≤ 248)
    (budgets : (u ≤ 238 ∧ v ≤ 238) ∨ u ≤ 224 ∨ v ≤ 224)
    (comparison : q ≤ 195472 - loss u - loss v)
    (charge : n ≤ q + 20062) : n ≤ 190034 := by
  rcases budgets with ⟨a,b⟩|a|b
  · unfold loss at comparison
    linarith only [comparison, charge,
      mul_nonneg (sub_nonneg.mpr a) (add_nonneg hu (by norm_num : (0:ℚ) ≤ 238)),
      mul_nonneg (sub_nonneg.mpr b) (add_nonneg hv (by norm_num : (0:ℚ) ≤ 238))]
  · have h := partial_loss hv vv
    unfold loss at comparison h
    linarith only [comparison,charge,h,
      mul_nonneg (sub_nonneg.mpr a) (add_nonneg hu (by norm_num : (0:ℚ) ≤ 224))]
  · have h := partial_loss hu uu
    unfold loss at comparison h
    linarith only [comparison,charge,h,
      mul_nonneg (sub_nonneg.mpr b) (add_nonneg hv (by norm_num : (0:ℚ) ≤ 224))]

theorem common_idle {n q u v : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (uu : u ≤ 248) (vv : v ≤ 248)
    (comparison : q ≤ 195472 - loss u - loss v)
    (charge : n ≤ q + 10576) : n ≤ 185408 := by
  linarith only [comparison,charge,partial_loss hu uu,partial_loss hv vv]

def ranges (j l p : ℚ) : Prop :=
  (j ≤ 248 ∧ l ≤ 188 ∧ p ≤ 9960) ∨
  (j ≤ 220 ∧ l ≤ 220 ∧ p ≤ 9960) ∨
  (j ≤ 224 ∧ l ≤ 217 ∧ p ≤ 8824) ∨
  (j ≤ 238 ∧ l ≤ 203 ∧ p ≤ 8824) ∨
  (j ≤ 246 ∧ l ≤ 196 ∧ p ≤ 8824) ∨
  (j ≤ 248 ∧ l ≤ 196 ∧ p ≤ 5228)

private theorem corner {n q u v p a b m : ℚ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (comparison : q ≤ 195472 - loss u - loss v)
    (charge : n ≤ q + 2*9130 + p) (row : u ≤ a ∧ v ≤ b ∧ p ≤ m)
    (test : 113328 + (a^2+b^2)/2 + 18260 + m ≤ 189972) : n ≤ 189972 := by
  obtain ⟨ua,vb,pm⟩ := row
  unfold loss at comparison
  linarith only [pm,test,comparison,charge,
    mul_nonneg (sub_nonneg.mpr ua) (add_nonneg hu (hu.trans ua)),
    mul_nonneg (sub_nonneg.mpr vb) (add_nonneg hv (hv.trans vb))]

theorem separate_idle {n q u v p : ℚ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ranges u v p)
    (comparison : q ≤ 195472 - loss u - loss v)
    (charge : n ≤ q + 2*9130 + p) : n ≤ 189972 := by
  rcases h with h|h|h|h|h|h <;>
    exact corner hu hv comparison charge h (by norm_num)

#print axioms baseline
#print axioms one_idle
#print axioms common_idle
#print axioms separate_idle
end IrvingLeather.Separator
