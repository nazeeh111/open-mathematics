import Direct.RepeatCutTraining

/-!
# A sufficient accuracy budget

The three inequalities are the width, discrepancy and batch-count
requirements with all rounding left to the choice of integers.
-/

open Finset UniformBarrier Direct.Repetition.Pivot
namespace Direct.Repetition.Cut

theorem allocation {ε τ : ℚ} {a b c v s H L z : ℕ}
    (eps : 0 ≤ ε) (nonneg : 0 ≤ τ) (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s) (hv : v ≤ s)
    (width : (s : ℚ) / 2^L ≤ ε / 16) (disc : (2 : ℚ)^H * s * τ ≤ ε / 16)
    (mass : (s : ℚ)^2 / 2^z ≤ ε / 4) :
    (a : ℚ) * (1 / 2^(L+1) + τ) + (2^H * (v : ℚ)) * τ +
      ((b*c : ℕ) : ℚ) / 2^z ≤ ε := by
  have A : (a : ℚ) ≤ s := Nat.cast_le.mpr ha
  have V : (v : ℚ) ≤ s := Nat.cast_le.mpr hv
  have B : (b : ℚ) ≤ s := Nat.cast_le.mpr hb
  have C : (c : ℚ) ≤ s := Nat.cast_le.mpr hc
  have step : (s : ℚ) ≤ 2^H * (s : ℚ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2) (n := H)) (Nat.cast_nonneg (α := ℚ) s)
  have first := (div_le_div_of_nonneg_right A (pow_nonneg zero_le_two L)).trans width
  have second := (mul_le_mul_of_nonneg_right (A.trans step) nonneg).trans disc
  have third := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left V (pow_nonneg zero_le_two H)) nonneg).trans disc
  have pairs : (b : ℚ) * c ≤ (s : ℚ)^2 := by
    rw [pow_two]
    exact mul_le_mul B C (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have last := (div_le_div_of_nonneg_right pairs (pow_nonneg zero_le_two z)).trans mass
  rw [mul_add,← mul_div_assoc,mul_one,pow_succ,← div_div,Nat.cast_mul]
  linarith only [first,second,third,last,eps]

variable {I J R : Type} [LinearOrder I] [Fintype I] [Fintype J] [Nonempty J]
  {M : R → Finset I} {sign : R → Bool} {D : Finset R} {t : DT I}
  {Q : J → Input I} {r k s L n e : ℕ} {ε : ℚ}

/-- A single sample may serve both for obtaining the forcing rows
and for controlling the error. No independent test sample is needed. -/
theorem accuracy (force : Forcing M sign D t) (cap : ∀ i, occurs i t ≤ r)
    (acc : Accurate Q e) (cover : ∀ j, ∃ a ∈ D, Agrees (M a) (Q j) (fun _ => sign a))
    (cache : D.card ≤ s) (size : t.leaves ≤ s)
    (pos : 0 < k) (enough : 4*(r*L) ≤ 2^k) (eps : 0 ≤ ε)
    (width : (s : ℚ) / 2^L ≤ ε / 16)
    (disc : (2 : ℚ)^(n*(k+k)) * s * ((e : ℚ) /
      ((Fintype.card (Input I) : ℚ) * Fintype.card J)) ≤ ε / 16)
    (mass : (s : ℚ)^2 / 2^(n*k) ≤ ε / 4) :
    let o := train M sign D L k n
    Fresh o blank ∧ depth o ≤ n*(k+k) ∧ o.leaves ≤ 2^(n*(k+k)) ∧
      ((errors t o).card : ℚ) / Fintype.card (Input I) ≤ ε := by
  obtain ⟨fresh,d,leaves,err⟩ := training_bound force cap acc cover L pos enough n
  refine ⟨fresh,d,leaves,err.trans (allocation eps ?_ ?_ ?_ ?_ size width disc mass)⟩
  · exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact (card_filter_le _ _).trans cache
  · exact (card_filter_le _ _).trans cache
  · exact (card_filter_le _ _).trans cache

end Direct.Repetition.Cut
