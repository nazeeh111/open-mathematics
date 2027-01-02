import Direct.SectionTransferGroup

/-!
# Summing the weight bound over the coefficient groups

A group is indexed by one ordered list of independent coefficient rows.
Evaluating such a list on a common full-rank matrix gives a Boolean code.
The full matrix makes this code injective on distinct lists. Each group
can use its own component decomposition and its own raw and tested blocks.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Transfer

variable {P I J K : Type} [Fintype P] [Fintype I] [Fintype K]

/-- The number of distinct lists is at most two to the product of their
dimensions. No lower bound on the number of groups is needed. -/
theorem coefficient_count (L : P → Matrix I K ℚ) (distinct : Function.Injective L)
    (basis : Matrix K K ℚ) (full : rowRank basis = Fintype.card K)
    (binary : ∀ p i j, (L p * basis) i j = 0 ∨ (L p * basis) i j = 1) :
    Fintype.card P ≤ 2 ^ (Fintype.card K * Fintype.card I) := by
  let code (p : P) (i : I) (j : K) := decide ((L p * basis) i j = 1)
  have inj : Function.Injective code := by
    intro p q same
    apply distinct
    apply cancel_full full
    apply Matrix.ext
    intro i d
    have eq := congrFun (congrFun same i) d
    rcases binary p i d with hp | hp <;> rcases binary q i d with hq | hq <;>
      simp [code, hp, hq] at eq ⊢
  simpa only [Fintype.card_fun, Fintype.card_bool, pow_mul] using
    Fintype.card_le_of_injective code inj

variable [Fintype J] [DecidableEq I] {A V : P → Type} [∀ p, LinearOrder (A p)]
    [∀ p, Fintype (A p)] [∀ p, Fintype (V p)] [∀ p, Nonempty (V p)]
    {C : ∀ p, A p → Type} [∀ p a, Fintype (C p a)]
    {B : ∀ p, Point (C p) × V p → Matrix I J ℚ}
    {G : ∀ p, Point (C p) × V p → Matrix I K ℚ}
    {z : ∀ p, Point (C p)} {T S b m w : ℕ}

/-- Bound (7) in assignment counts. For a Boolean component of width `d`,
the corresponding summand is `2^(-d)`. Here `r = Fintype.card K` is the
number of raw columns and `b` bounds changes per raw entry. -/
theorem total_bound (L : P → Matrix I K ℚ) (distinct : Function.Injective L)
    (basis : Matrix K K ℚ) (full : rowRank basis = Fintype.card K)
    (binary : ∀ p i j, (L p * basis) i j = 0 ∨ (L p * basis) i j = 1)
    (rows : Fintype.card I ≤ Fintype.card K)
    (readout : P → Matrix I K ℚ → Matrix I J ℚ)
    (read : ∀ p x, B p x = readout p (G p x)) (bound : ∀ p, BoundedChanges (G p) (z p) b)
    (dense : ∀ p, Fintype.card (Point (C p) × V p) ≤ 2 ^ T * #(fullWords (B p)))
    (σ : ∀ p a, C p a → C p a)
    (pairs : ∀ p a, 2 ^ T * S * #(badPairs (block (B p) a)) ≤
      Fintype.card (Rest (C p) (V p) a) * Fintype.card (Rest (C p) (V p) a))
    (many : ∀ p a, Fintype.card (C p a × Rest (C p) (V p) a) <
      S * #(changes (block (B p) a) (σ p a)))
    (half : 2 * 2 ^ T ≤ S) (width : ∀ p a, Fintype.card (C p a) ≤ 2 ^ w)
    (enough : b * Fintype.card K * Fintype.card K < m)
    (margin : 2 ^ T * (m * 2 ^ (m * w)) < S) :
    (∑ p, ∑ a, (Fintype.card (C p a) : ℝ)⁻¹) ≤
      (2 : ℝ) ^ (Fintype.card K * Fintype.card K) *
        (8 * (T : ℝ) + ↑(b * Fintype.card K * Fintype.card K)) := by
  have labels := (coefficient_count L distinct basis full binary).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ rows))
  have cap := Nat.mul_le_mul_right (Fintype.card K) (Nat.mul_le_mul_left b rows)
  calc
    _ ≤ ∑ _p : P, (8 * (T : ℝ) + ↑(b * Fintype.card K * Fintype.card K)) := by
      apply sum_le_sum
      intro p _
      exact (group_bound (readout p) (read p) (bound p) (dense p) (σ p) (pairs p)
        (many p) half (width p) (cap.trans_lt enough) margin).trans
          (add_le_add le_rfl (Nat.cast_le.mpr cap))
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast labels) (by positivity)

end Direct.Section.Transfer
