import Direct.SectionSpliceCert
import Direct.FitFieldExist

/-!
# A small universal family of words

A nonempty subcube with at most `d` pins has mass at least `2⁻ᵈ`.
Tolerance strictly below that mass forces the discrepancy sample to hit
the subcube. In particular the finite-field sample can be fixed before
choosing the event or any mask.
-/

open Finset UniformBarrier Direct.Fit Direct.Repetition.Prune
namespace Direct.Section.Splice

variable {I J : Type} [DecidableEq I] [Fintype I] {d : ℕ}

theorem universal_of_regular [Fintype J] {W : J → Input I} {δ : ℚ}
    (reg : Regular W δ) (small : δ < 1 / (2 : ℚ)^d) : Universal W d := by
  intro S size x
  classical
  let C := univ.filter fun y => Agrees S y x
  have mem (y : Input I) : y ∈ C ↔ Agrees S y x := by simp [C]
  have cell : Cell C S := by
    intro u hu v
    rw [mem]
    have eq := (mem u).mp hu
    exact ⟨fun ok i hi => (ok i hi).trans (eq i hi).symm,
      fun ok i hi => (ok i hi).trans (eq i hi)⟩
  have fill : Fintype.card (Input I) ≤ C.card * 2^d := by
    rw [← card_univ]
    apply (refill_bound univ C S x ?_).trans
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) size)
    · exact fun _ _ => (mem _).mpr fun i hi => by simp [overwrite, hi]
  have lower : 1 / (2 : ℚ)^d ≤ avg (fun y => if y ∈ C then 1 else 0) := by
    rw [avg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have e : univ.filter (fun y => y ∈ C) = C := by ext; simp
    rw [e, div_le_div_iff₀ (by positivity) (volume_pos I), one_mul]
    exact_mod_cast fill
  by_contra missing
  have zero : empirical W (fun y => if y ∈ C then 1 else 0) = 0 := by
    have absent (j : J) : W j ∉ C := fun h => missing ⟨j, (mem _).mp h⟩
    simp [empirical, absent]
  have err := reg.cell _ _ cell
  rw [zero, zero_sub, abs_neg] at err
  exact (not_le_of_gt small) ((lower.trans (le_abs_self _)).trans err)

theorem exists_universal (I : Type) [DecidableEq I] [Fintype I] (d : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) ≤
      (2 * max 1 ((Fintype.card I : ℚ) / (1 / 2^(d+1))))^2 ∧
      ∃ W : Fin n → Input I, Universal W d := by
  obtain ⟨n, pos, size, W, ok⟩ := exists_regular_sample I
    (show 0 < (1 : ℚ) / 2^(d+1) by positivity)
  exact ⟨n, pos, size, W, universal_of_regular ok
    (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self d)))⟩

end Direct.Section.Splice
