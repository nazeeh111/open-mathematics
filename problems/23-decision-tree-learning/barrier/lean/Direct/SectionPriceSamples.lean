import Direct.SectionPriceReady
import Direct.SectionSpliceWords

/-!
# Choosing the three samples before seeing the target

The edge sample and the mask sample need discrepancy estimates. The exact
tests use a universal family. All three bounds apply to explicit finite
ordinal index sets and allow repeated words.
-/

open Finset UniformBarrier Direct.Section.Splice
namespace Direct.Section.Price

/-- The finite-field sample size bound at dimension `n` and tolerance `ε`. -/
def sampleCap (n : ℕ) (ε : ℚ) := (2 * max 1 ((n : ℚ) / ε))^2

theorem exists_ready (I : Type) [DecidableEq I] [Fintype I]
    {order : List I} (all : order.toFinset = univ) (d b ℓ : ℕ) {τ : ℚ} (pos : 0 < τ) :
    ∃ h j k : ℕ, 0 < h ∧ 0 < j ∧ 0 < k ∧
      (h : ℚ) ≤ sampleCap (Fintype.card I) (edgeTolerance d b τ) ∧
      (j : ℚ) ≤ sampleCap (Fintype.card (I ⊕ I)) (1 / 2^(6*d+1)) ∧
      (k : ℚ) ≤ sampleCap (Fintype.card (I ⊕ I)) (maskTolerance d b ℓ τ) ∧
      ∃ (V : Fin h → Input I) (W : Fin j → Input (I ⊕ I)) (M : Fin k → Input (I ⊕ I)),
        Ready V W M order d b ℓ τ := by
  obtain ⟨h, ph, ch, V, edges⟩ :=
    Direct.Fit.exists_regular_sample I (edgeTolerance_pos d b pos)
  obtain ⟨j, pj, cj, W, universal⟩ := exists_universal (I ⊕ I) (6*d)
  obtain ⟨k, pk, ck, M, masks⟩ :=
    Direct.Fit.exists_regular_sample (I ⊕ I) (maskTolerance_pos d b ℓ pos)
  exact ⟨h, j, k, ph, pj, pk, ch, cj, ck, V, W, M, pos, all, universal, edges, masks⟩

/-- Closed form of the list bound for arbitrary rational activity. -/
theorem catalogueCap_eq (b ℓ : ℕ) (τ : ℚ) :
    catalogueCap b ℓ τ = (2 : ℚ)^(11 + (b-1)*4 + (2*ℓ+b)) / τ^4 := by
  rw [catalogueCap, directCap, threshold, cutoff, pow_add 2 (11 + (b-1)*4),
    pow_add 2 11, pow_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv]
  ring_nf
  rw [inv_inv]
  ring

/-- If the activity threshold is at least `2^(-a)`, the size exponent is
at most `11 + 5b + 2ℓ + 4a`. -/
theorem catalogueCap_dyadic (b ℓ : ℕ) {τ : ℚ} {a : ℕ}
    (pos : 0 < τ) (enough : 1 ≤ τ * 2^a) :
    catalogueCap b ℓ τ ≤ (2 : ℚ)^(11 + 5*b + 2*ℓ + 4*a) := by
  rw [catalogueCap_eq]
  let n := 11 + (b-1)*4 + (2*ℓ+b)
  calc
    _ ≤ (2 : ℚ)^(n + a*4) := by
      rw [div_le_iff₀ (pow_pos pos _), pow_add (2 : ℚ) n (a*4), pow_mul (2 : ℚ) a 4, mul_assoc,
        ← mul_pow, mul_comm ((2 : ℚ)^a)]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ enough)
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold n; omega)

end Direct.Section.Price
