import Direct.FitDiscBias
import Mathlib.Algebra.Polynomial.Roots

/-!
# A deterministic sample from pairs of field elements

For a uniformly enumerated pair (a, z), bit i is a binary additive
character evaluated at z times a to the power i. A parity on a nonempty
set of positions corresponds to a nonzero polynomial with those powers.
For fixed a the signs sum to zero over z unless a is a root. Thus the
bias is exactly the fraction of field elements that are roots.
-/

open Finset UniformBarrier Polynomial
namespace Direct.Fit

variable {K : Type}

/-- A nonzero map from field addition to binary addition. -/
structure IsBitCharacter [Add K] (χ : K → Bool) : Prop where
  add (x y : K) : χ (x + y) = Bool.xor (χ x) (χ y)
  nonzero : ∃ x, χ x = true

variable [Field K] {χ : K → Bool} {n : ℕ}

/-- Each of the `Q^2` field pairs supplies one word of length `n`. -/
def fieldSample (n : ℕ) (χ : K → Bool) (p : K × K) (i : Fin n) : Bool :=
  χ (p.2 * p.1 ^ i.val)

private def fieldSign (χ : K → Bool) (x : K) : ℚ :=
  if χ x then -1 else 1

private theorem IsBitCharacter.sign_zero (h : IsBitCharacter χ) : fieldSign χ 0 = 1 := by
  have eq := h.add 0 0
  cases e : χ 0 <;> simp [fieldSign, e] at eq ⊢

private theorem IsBitCharacter.sign_add (h : IsBitCharacter χ) (x y : K) :
    fieldSign χ (x + y) = fieldSign χ x * fieldSign χ y := by
  unfold fieldSign
  rw [h.add]
  cases χ x <;> cases χ y <;> norm_num [Bool.xor]

private theorem IsBitCharacter.parity_eval (h : IsBitCharacter χ) (T : Finset (Fin n))
    (a z : K) :
    parity T (fieldSample n χ (a, z)) = fieldSign χ (z * ∑ i ∈ T, a ^ i.val) := by
  induction T using Finset.induction_on with
  | empty => simp [parity, h.sign_zero]
  | @insert i T fresh ih =>
    rw [sum_insert fresh, mul_add, h.sign_add, ← ih]
    unfold parity
    rw [prod_insert fresh]
    rfl

variable [Fintype K]

/-- Translation by an element with negative sign pairs opposite signs. -/
private theorem IsBitCharacter.sum_sign [DecidableEq K] (h : IsBitCharacter χ) (v : K) :
    (∑ z, fieldSign χ (z * v)) = if v = 0 then (Fintype.card K : ℚ) else 0 := by
  by_cases zero : v = 0
  · simp [zero, h.sign_zero]
  rw [if_neg zero]
  obtain ⟨u, hu⟩ := h.nonzero
  have neg : fieldSign χ u = -1 := if_pos hu
  have shift := Equiv.sum_comp (Equiv.addRight (u / v)) (fun z => fieldSign χ (z * v))
  simp only [Equiv.coe_addRight, add_mul, div_mul_cancel₀ _ zero, h.sign_add, neg,
    mul_neg_one, sum_neg_distrib] at shift
  linarith only [shift]

/-- For every parity the empirical signed mean is a root probability. -/
theorem IsBitCharacter.parity_eq [DecidableEq K] (h : IsBitCharacter χ)
    (T : Finset (Fin n)) :
    empirical (fieldSample n χ) (parity T) =
      ((univ.filter fun a : K => (∑ i ∈ T, a ^ i.val) = 0).card : ℚ) / Fintype.card K := by
  rw [empirical, Fintype.sum_prod_type]
  simp_rw [h.parity_eval, h.sum_sign]
  rw [← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private theorem field_roots_le [DecidableEq K] {T : Finset (Fin n)} (ne : T.Nonempty) :
    (univ.filter fun a : K => (∑ i ∈ T, a ^ i.val) = 0).card ≤ n - 1 := by
  let p : K[X] := ∑ i ∈ T, X ^ i.val
  have nz : p ≠ 0 := by
    obtain ⟨j, hj⟩ := ne
    have one : p.coeff j.val = 1 := by
      simp [p, finset_sum_coeff, coeff_X_pow, Fin.val_inj, hj]
    intro eq
    simp [eq] at one
  have deg : p.natDegree ≤ n - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [natDegree_X_pow]
    omega
  refine (card_le_card ?_).trans
    ((Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans deg))
  intro a ha
  rw [Multiset.mem_toFinset, mem_roots nz, IsRoot]
  simpa only [p, eval_finset_sum, eval_pow, eval_X] using (mem_filter.mp ha).2

/-- Distinct powers make every nonempty parity polynomial nonzero,
even in characteristic two. -/
theorem IsBitCharacter.parity_le (h : IsBitCharacter χ) {T : Finset (Fin n)}
    (ne : T.Nonempty) :
    |empirical (fieldSample n χ) (parity T)| ≤ ((n - 1 : ℕ) : ℚ) / Fintype.card K := by
  classical
  rw [h.parity_eq, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (field_roots_le ne)) (Nat.cast_nonneg _)

/-- The same bound holds after selecting any distinct coordinates. -/
theorem IsBitCharacter.regular_on (h : IsBitCharacter χ) {I : Type} [Fintype I] [DecidableEq I]
    (idx : I ↪ Fin n) {δ : ℚ} (size : (n : ℚ) ≤ δ * Fintype.card K) :
    Regular (fun p i => fieldSample n χ p (idx i)) δ := by
  have pos : (0 : ℚ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  refine regular_of_parity (nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans size) pos) ?_
  intro T ne
  have bound := h.parity_le (T := T.map idx) ne.map
  have reduced : ((n - 1 : ℕ) : ℚ) / Fintype.card K ≤ δ :=
    (div_le_iff₀ pos).mpr ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans size)
  simpa only [empirical, parity, prod_map] using bound.trans reduced

theorem IsBitCharacter.regular (h : IsBitCharacter χ) (n : ℕ) {δ : ℚ}
    (size : (n : ℚ) ≤ δ * Fintype.card K) : Regular (fieldSample n χ) δ :=
  h.regular_on (Function.Embedding.refl (Fin n)) size

end Direct.Fit
