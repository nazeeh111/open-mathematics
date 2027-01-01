import Direct.FitField
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A polynomial number of deterministic centers

Choose a basis coordinate in the binary field of order Q. Enumerating
all Q² pairs gives a regular sample. Reindexing those pairs by a single
finite ordinal makes the sample size explicit for every finite set of
input coordinates.
-/

open UniformBarrier
namespace Direct.Fit

/-- Any basis coordinate is a nonzero binary additive character. -/
theorem exists_bitCharacter (K : Type) [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] : ∃ χ : K → Bool, IsBitCharacter χ := by
  let e := (Module.finBasis (ZMod 2) K).equivFun
  let i : Fin (Module.finrank (ZMod 2) K) := ⟨0, Module.finrank_pos⟩
  refine ⟨fun x => decide (e x i ≠ 0), ?_, ?_⟩
  · intro x y
    have truth : ∀ a b : ZMod 2, decide (a + b ≠ 0) =
        Bool.xor (decide (a ≠ 0)) (decide (b ≠ 0)) := by decide
    rw [map_add, Pi.add_apply]
    exact truth _ _
  · refine ⟨e.symm (fun _ => 1), ?_⟩
    simp

variable {I : Type} [Fintype I] [DecidableEq I] {δ : ℚ}

/-- Renaming the sample indices preserves every statistic, including
multiplicities of repeated words. -/
theorem Regular.reindex {J L : Type} [Fintype J] [Fintype L] {W : J → Input I}
    (h : Regular W δ) (e : L ≃ J) : Regular (fun a => W (e a)) δ where
  nonempty := h.nonempty.map e.symm
  cell C S hc := by
    have mean (g : Input I → ℚ) : empirical (fun a => W (e a)) g = empirical W g := by
      rw [empirical, empirical, Fintype.card_congr e]
      exact congrArg (· / (Fintype.card J : ℚ)) (e.sum_comp fun j => g (W j))
    rw [mean]
    exact h.cell C S hc

/-- Any positive extension degree with a large enough field works. -/
theorem exists_power_sample (I : Type) [Fintype I] [DecidableEq I] {b : ℕ}
    (hb : 0 < b) (size : (Fintype.card I : ℚ) ≤ δ * 2^b) :
    ∃ W : Fin ((2^b)^2) → Input I, Regular W δ := by
  let K := GaloisField 2 b
  letI : Fintype K := Fintype.ofFinite K
  have order : Fintype.card K = 2^b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b hb.ne'
  obtain ⟨χ, h⟩ := exists_bitCharacter K
  have reg := h.regular_on (Fintype.equivFin I).toEmbedding (δ := δ) (by simpa [order] using size)
  have count : Fintype.card (K × K) = (2^b)^2 := by rw [Fintype.card_prod, order, sq]
  exact ⟨_, reg.reindex (Fintype.equivFinOfCardEq count).symm⟩

/-- For every positive tolerance, one common sample of size at most
four times the square of `max 1 (n / δ)` works for all faces. -/
theorem exists_regular_sample (I : Type) [Fintype I] [DecidableEq I] (d : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ (N : ℚ) ≤ (2 * max 1 ((Fintype.card I : ℚ) / δ))^2 ∧
      ∃ W : Fin N → Input I, Regular W δ := by
  let q := max 1 ((Fintype.card I : ℚ) / δ)
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ q from le_max_left _ _)
    (by norm_num : (1 : ℚ) < 2)
  have size : (Fintype.card I : ℚ) ≤ δ * 2^(m+1) := by
    rw [mul_comm, ← div_le_iff₀ d]
    exact (le_max_right _ _).trans hi.le
  refine ⟨(2^(m+1))^2, Nat.pow_pos (Nat.pow_pos (by decide)), ?_,
    exists_power_sample I (Nat.succ_pos m) size⟩
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  apply pow_le_pow_left₀ (pow_nonneg zero_le_two _)
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left lo zero_le_two

end Direct.Fit
