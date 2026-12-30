import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional covers from repeated rows

Minimize the sum of squared deficits over all nonnegative coordinate weights
of total cost at most `C`. If any row is short of one, round the deficits to
integer multiplicities. The hypothesis on repeated rows supplies a coordinate
toward which a small transfer of weight strictly improves the minimum.
-/

open Finset
namespace Direct.PolySign

variable {I R : Type} {C : ℝ}

private theorem repetition_count [DecidableEq I] [Fintype R] (A : R → Finset I)
    (hyp : ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (g : J → R),
      ∃ i, (Fintype.card J : ℝ) ≤ C * ↑(univ.filter (fun j => i ∈ A (g j))).card)
    (n : R → ℕ) (hn : 0 < ∑ r, (n r : ℝ)) :
    ∃ i, (∑ r, (n r : ℝ)) ≤ C * ∑ r, if i ∈ A r then (n r : ℝ) else 0 := by
  classical
  have hcard : (Fintype.card (Σ r, Fin (n r)) : ℝ) = ∑ r, (n r : ℝ) := by
    simp [Fintype.card_sigma, Nat.cast_sum]
  have hpos : 0 < (Fintype.card (Σ r, Fin (n r)) : ℝ) := hcard.symm ▸ hn
  letI : Nonempty (Σ r, Fin (n r)) := Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
  obtain ⟨i, hi⟩ := hyp (Σ r, Fin (n r)) Sigma.fst
  rw [hcard, ← sum_boole, Fintype.sum_sigma] at hi
  refine ⟨i, hi.trans_eq (congrArg (C * ·) (sum_congr rfl ?_))⟩
  intro r _
  by_cases h : i ∈ A r <;> simp [h]

/-- The strict gap above `B` absorbs all rounding errors, at most one per row. -/
private theorem improving_coordinate [DecidableEq I] [Fintype R] (hC : 0 ≤ C)
    (A : R → Finset I)
    (hyp : ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (g : J → R),
      ∃ i, (Fintype.card J : ℝ) ≤ C * ↑(univ.filter (fun j => i ∈ A (g j))).card)
    (v : R → ℝ) (hv : ∀ r, 0 ≤ v r) {B : ℝ} (hB : 0 ≤ B) (hlt : B < ∑ r, v r) :
    ∃ i, B < ∑ r, v r * (if i ∈ A r then C else 0) := by
  let N : ℝ := (Fintype.card R + 1 : ℝ) / ((∑ r, v r) - B)
  have hgap := sub_pos.mpr hlt
  have hN : 0 < N := div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) hgap
  have hscale : N * ((∑ r, v r) - B) = Fintype.card R + 1 :=
    div_mul_cancel₀ _ hgap.ne'
  let n (r : R) := ⌊N * v r⌋₊
  have hround : N * B < ∑ r, (n r : ℝ) := by
    calc
      N * B < ∑ r, (N * v r - 1) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
        linarith only [hscale]
      _ ≤ ∑ r, (n r : ℝ) := sum_le_sum fun r _ => (Nat.sub_one_lt_floor _).le
  obtain ⟨i, hi⟩ := repetition_count A hyp n ((mul_nonneg hN.le hB).trans_lt hround)
  refine ⟨i, (mul_lt_mul_iff_of_pos_left hN).mp (hround.trans_le (hi.trans ?_))⟩
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro r _
  by_cases hr : i ∈ A r
  · simp only [if_pos hr]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hN.le (hv r))) hC).trans_eq
      (by ring)
  · simp [hr]

private noncomputable def deficit (x : ℝ) : ℝ := max 0 (1 - x)

private noncomputable def penalty [Fintype R] (x : R → ℝ) : ℝ :=
  ∑ r, (deficit (x r)) ^ 2

/-- A strict increase in the deficit-weighted sum of row loads lowers the
penalty somewhere on the line segment, even when some loads cross one. -/
private theorem smaller_penalty [Fintype R] (x y : R → ℝ)
    (h : (∑ r, deficit (x r) * x r) < ∑ r, deficit (x r) * y r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      penalty (fun r => (1 - t) * x r + t * y r) < penalty x := by
  let d (r : R) := x r - y r
  let B := ∑ r, deficit (x r) * d r
  let Q := ∑ r, d r ^ 2
  have hB : B < 0 := by
    simp only [B, d, mul_sub, sum_sub_distrib]
    exact sub_neg.mpr h
  have hQ : 0 < Q + 1 := add_pos_of_nonneg_of_pos
    (sum_nonneg fun r _ => sq_nonneg (d r)) zero_lt_one
  let t := min 1 (-B / (Q + 1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hB) hQ)
  have hstep : t * (Q + 1) ≤ -B := (le_div_iff₀ hQ).mp (min_le_right _ _)
  have hdec : 2 * B + t * Q < 0 := by linarith only [hstep, hB, ht]
  refine ⟨t, ht.le, min_le_left _ _, ?_⟩
  calc
    penalty (fun r => (1 - t) * x r + t * y r) ≤ ∑ r, (deficit (x r) + t * d r) ^ 2 := by
      apply sum_le_sum
      intro r _
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (show 0 ≤ deficit _ from le_max_left _ _)]
      refine max_le (abs_nonneg _) (le_trans ?_ (le_abs_self _))
      have hx : 1 - x r ≤ deficit (x r) := le_max_right _ _
      dsimp only [d]
      linarith only [hx]
    _ = penalty x + t * (2 * B + t * Q) := by
      dsimp only [penalty, B, Q]
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    _ < penalty x := add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hdec)

private theorem minimize_budget [Fintype I] (hC : 0 ≤ C)
    {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ C ∧
      ∀ u : I → ℝ, (∀ i, 0 ≤ u i) → (∑ i, u i) ≤ C → f w ≤ f u := by
  let S := Set.Icc (fun _ : I => (0 : ℝ)) (fun _ => C) ∩
    {w : I → ℝ | (∑ i, w i) ≤ C}
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)
  have hn : S.Nonempty := by
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ => hC⟩, ?_⟩
    simpa using hC
  obtain ⟨w, hw, hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
  refine ⟨w, hw.1.1, hw.2, ?_⟩
  intro u hu hs
  exact isMinOn_iff.mp hmin u ⟨⟨hu, fun i =>
    (single_le_sum (fun j _ => hu j) (mem_univ i)).trans hs⟩, hs⟩

/-- A finite family of sets has a fractional cover of cost at most `C` if
every nonempty list of rows, allowing repetitions, has some coordinate
whose number of occurrences times `C` is at least the list length. -/
theorem finite_cover_exact [Fintype I] [DecidableEq I] [Fintype R]
    (hC : 0 ≤ C) (A : R → Finset I)
    (hyp : ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (g : J → R),
      ∃ i, (Fintype.card J : ℝ) ≤ C * ↑(univ.filter (fun j => i ∈ A (g j))).card) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ C ∧ ∀ r, 1 ≤ ∑ i ∈ A r, w i := by
  let load (w : I → ℝ) (r : R) := ∑ i ∈ A r, w i
  have hc : Continuous (fun w => penalty (load w)) := by
    refine continuous_finset_sum _ ?_
    intro r _
    refine (Continuous.max continuous_const (Continuous.sub continuous_const ?_)).pow _
    exact continuous_finset_sum _ fun i _ => continuous_apply i
  obtain ⟨w, hw, hs, hmin⟩ := minimize_budget hC hc
  refine ⟨w, hw, hs, ?_⟩
  intro r
  by_contra! hbad
  let v (s : R) := deficit (load w s)
  have h0 (s : R) : 0 ≤ v s := le_max_left _ _
  have h1 (s : R) : 0 ≤ load w s := sum_nonneg fun i _ => hw i
  have hlt : (∑ s, v s * load w s) < ∑ s, v s := by
    refine sum_lt_sum ?_ ⟨r, mem_univ _, ?_⟩
    · intro s _
      rcases le_total (load w s) 1 with h | h
      · exact mul_le_of_le_one_right (h0 s) h
      · have hv : v s = 0 := max_eq_left (sub_nonpos.mpr h)
        simp [hv]
    · have hp : 0 < v r := (sub_pos.mpr hbad).trans_le (le_max_right _ _)
      exact mul_lt_of_lt_one_right hp hbad
  obtain ⟨i, hi⟩ := improving_coordinate hC A hyp v h0
    (sum_nonneg fun s _ => mul_nonneg (h0 s) (h1 s)) hlt
  obtain ⟨t, ht, ht1, himp⟩ := smaller_penalty (load w)
    (fun s => if i ∈ A s then C else 0) hi
  let u (j : I) := (1 - t) * w j + t * (if j = i then C else 0)
  have hu (j : I) : 0 ≤ u j := add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht1) (hw j))
    (mul_nonneg ht (by split <;> first | exact hC | exact le_rfl))
  have sum_u (S : Finset I) : (∑ j ∈ S, u j) =
      (1 - t) * (∑ j ∈ S, w j) + t * (if i ∈ S then C else 0) := by
    dsimp only [u]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq']
  have hsum : (∑ j, u j) ≤ C := by
    rw [sum_u, if_pos (mem_univ i)]
    have h := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht1)
    linarith only [h]
  have hload : load u = fun s => (1 - t) * load w s + t * (if i ∈ A s then C else 0) :=
    funext fun s => sum_u (A s)
  have h := hmin u hu hsum
  rw [hload] at h
  exact not_le_of_gt himp h

/-- A relaxed form of `finite_cover_exact` convenient for the selector estimate. -/
theorem finite_cover [Fintype I] [DecidableEq I] [Fintype R]
    (hC : 1 ≤ C) (A : R → Finset I)
    (hyp : ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (g : J → R),
      ∃ i, (Fintype.card J : ℝ) ≤ C * ↑(univ.filter (fun j => i ∈ A (g j))).card) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 4 * C ∧ ∀ r, 1 ≤ ∑ i ∈ A r, w i := by
  obtain ⟨w, hw, hs, hhit⟩ := finite_cover_exact (zero_le_one.trans hC) A hyp
  exact ⟨w, hw, hs.trans (by linarith only [hC]), hhit⟩

end Direct.PolySign
