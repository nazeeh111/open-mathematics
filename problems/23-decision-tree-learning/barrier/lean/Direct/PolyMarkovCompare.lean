import Direct.PolyWaveBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint comparison by alternation

A degree-`n` polynomial with alternating signs at `n+1` nonnegative
points has a root in each gap. If it starts positive, its linear coefficient
is nonpositive. Factoring one root at a time proves this assertion without
a formula for the roots or a differentiability assumption.
-/

open Polynomial

namespace Direct.PolySign

private theorem points_le {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i < n, a i < a (i+1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : a i ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (ha j hj).le

/-- Removing the first positive root and reversing the sign preserves the
alternation on the remaining points and positivity at zero. -/
private theorem alternating_coeff_nonpos {n : ℕ} (q : Polynomial ℝ) (a : ℕ → ℝ)
    (hd : q.natDegree ≤ n) (h0 : 0 < q.eval 0) (ha0 : 0 ≤ a 0)
    (ha : ∀ i < n, a i < a (i+1))
    (hs : ∀ i ≤ n, if Even i then 0 < q.eval (a i) else q.eval (a i) < 0) :
    q.coeff 1 ≤ 0 := by
  induction n generalizing q a with
  | zero =>
    exact (coeff_eq_zero_of_natDegree_lt (show q.natDegree < 1 from Nat.lt_succ_of_le hd)).le
  | succ n ih =>
    have hleft : 0 < q.eval (a 0) := by simpa using hs 0 (Nat.zero_le _)
    have hright : q.eval (a 1) < 0 := by simpa using hs 1 (Nat.succ_pos _)
    obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ :=
      intermediate_value_Ioo' (ha 0 (Nat.succ_pos n)).le
        (wave_eval_continuous q).continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨hright, hleft⟩)
    have hrpos : 0 < r := ha0.trans_lt hr0
    obtain ⟨s, hfac⟩ := dvd_iff_isRoot.mpr (show q.IsRoot r from hr)
    rw [hfac, eval_mul, eval_sub, eval_X, eval_C, zero_sub, neg_mul] at h0
    have hs0 : s.eval 0 < 0 := neg_of_mul_neg_right (neg_of_neg_pos h0) hrpos.le
    have hsne : s ≠ 0 := by
      intro he
      rw [he, eval_zero] at hs0
      exact lt_irrefl _ hs0
    rw [hfac, natDegree_mul (X_sub_C_ne_zero r) hsne, natDegree_X_sub_C, add_comm] at hd
    have hdeg : (-s).natDegree ≤ n := by
      rw [natDegree_neg]
      exact Nat.le_of_succ_le_succ hd
    have hshift : (-s).coeff 1 ≤ 0 := by
      refine ih (-s) (fun i => a (i+1)) hdeg (by rw [eval_neg]; exact neg_pos.mpr hs0)
        (hrpos.trans hr1).le (fun i hi => ha (i+1) (Nat.succ_lt_succ hi)) ?_
      intro i hi
      have hsign := hs (i+1) (Nat.succ_le_succ hi)
      rw [hfac, eval_mul, eval_sub, eval_X, eval_C] at hsign
      have hpos : 0 < a (i+1) - r :=
        sub_pos.mpr (hr1.trans_le (points_le ha (Nat.succ_le_succ (Nat.zero_le i))
          (Nat.succ_le_succ hi)))
      rw [eval_neg]
      by_cases he : Even i
      · rw [if_neg (mt Nat.even_add_one.mp (not_not.mpr he))] at hsign
        rw [if_pos he]
        exact neg_pos.mpr (neg_of_mul_neg_right hsign hpos.le)
      · rw [if_pos (Nat.even_add_one.mpr he)] at hsign
        rw [if_neg he]
        exact neg_neg_of_pos (pos_of_mul_pos_right hsign hpos.le)
    rw [coeff_neg] at hshift
    rw [hfac, sub_mul, coeff_sub, coeff_X_mul s 0, coeff_C_mul, coeff_zero_eq_eval_zero]
    exact sub_nonpos.mpr (hs0.le.trans (mul_nonneg hrpos.le (neg_nonpos.mp hshift)))


/-- Comparison at the alternating nodes of a polynomial rising from zero.
Using a height strictly larger than the bound on `p` gives strict signs at
every node. Order density then recovers the original height. -/
theorem endpoint_of_alternation {n : ℕ} (w : Polynomial ℝ) (a : ℕ → ℝ)
    (hw : w.natDegree ≤ n) (hw1 : 0 < w.coeff 1)
    (ha0 : a 0 = 0) (ha : ∀ i < n, a i < a (i+1)) (han : a n ≤ 1)
    (halt : ∀ i ≤ n, w.eval (a i) = if Even i then 0 else 1)
    (p : Polynomial ℝ) (hd : p.natDegree ≤ n) {L : ℝ}
    (hb : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |p.eval x| ≤ L) :
    -(p.coeff 1) ≤ 2 * w.coeff 1 * L := by
  rw [mul_comm (2 * _), ← div_le_iff₀ (mul_pos two_pos hw1)]
  apply le_of_forall_gt_imp_ge_of_dense
  intro B hB
  let q : Polynomial ℝ := C B - C (2 * B) * w - p
  have hq : q.natDegree ≤ n := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hd)
    refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans hw))
    rw [natDegree_C]
    exact Nat.zero_le _
  have hs (i : ℕ) (hi : i ≤ n) :
      if Even i then 0 < q.eval (a i) else q.eval (a i) < 0 := by
    have hlo : 0 ≤ a i := ha0.ge.trans (points_le ha (Nat.zero_le i) hi)
    have hhi : a i ≤ 1 := (points_le ha hi le_rfl).trans han
    obtain ⟨hl, hu⟩ := abs_le.mp (hb _ hlo hhi)
    simp only [q, eval_sub, eval_C, eval_mul, halt i hi]
    by_cases he : Even i
    · simp only [if_pos he, mul_zero, sub_zero]
      exact sub_pos.mpr (hu.trans_lt hB)
    · simp only [if_neg he, mul_one]
      linarith only [hl, hB]
  have hq0 : 0 < q.eval 0 := by simpa [ha0] using hs 0 (Nat.zero_le _)
  have hc := alternating_coeff_nonpos q a hq hq0 ha0.ge ha hs
  simp only [q, coeff_sub, coeff_C_ne_zero one_ne_zero, coeff_C_mul] at hc
  rw [div_le_iff₀ (mul_pos two_pos hw1)]
  linarith only [hc]

end Direct.PolySign
