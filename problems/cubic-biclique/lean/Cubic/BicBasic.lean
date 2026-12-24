import Cubic.Base

/-! Finite sums for complete bipartite graphs, including signed interactions. -/
noncomputable section
namespace Cubic
open Finset
variable {S : Type*} [Fintype S] {W : Matrix S S ℝ}

omit [Fintype S] in
theorem tilt_nonneg (hW : ∀ i j, 0 ≤ W i j) {m : S → ℝ} (hm : ∀ i, 0 ≤ m i)
    (x y : S) : 0 ≤ tilt W m x y := mul_nonneg (hm y) (hW x y)

theorem bic_nonneg (hW : ∀ i j, 0 ≤ W i j) {m n : S → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (a b : ℕ) :
    0 ≤ bic W m n a b := by
  exact sum_nonneg fun xs _ => mul_nonneg (prod_nonneg fun i _ => hm (xs i))
    (pow_nonneg (sum_nonneg fun y _ => mul_nonneg (hn y)
      (prod_nonneg fun i _ => hW (xs i) y)) b)

theorem bic_expand (W : Matrix S S ℝ) (m n : S → ℝ) (a b : ℕ) :
    bic W m n a b = ∑ xs : Fin a → S, ∑ ys : Fin b → S,
      (∏ i, m (xs i)) * (∏ j, n (ys j)) * ∏ i, ∏ j, W (xs i) (ys j) := by
  unfold bic
  apply sum_congr rfl
  intro xs _
  have hp := Fintype.prod_sum (fun (_ : Fin b) (y : S) => n y * ∏ i, W (xs i) y)
  rw [prod_const, card_univ, Fintype.card_fin] at hp
  rw [hp, mul_sum]
  apply sum_congr rfl
  intro ys _
  rw [prod_mul_distrib, ← mul_assoc, prod_comm (s := (univ : Finset (Fin b)))]

theorem bic_swap (hs : ∀ i j, W i j = W j i) (m n : S → ℝ) (a b : ℕ) :
    bic W m n a b = bic W n m b a := by
  rw [bic_expand, bic_expand, sum_comm]
  apply sum_congr rfl
  intro ys _
  apply sum_congr rfl
  intro xs _
  rw [mul_comm (∏ i, m (xs i)), prod_comm]
  congr 1
  exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => hs _ _

theorem bic_succ_left (W : Matrix S S ℝ) (m n : S → ℝ) (k r : ℕ) :
    bic W m n (k+1) r = ∑ x, m x * bic W m (tilt W n x) k r := by
  unfold bic
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => S)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro xs _
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    tilt, mul_assoc]

theorem bic_succ_right (hs : ∀ i j, W i j = W j i) (m n : S → ℝ) (a b : ℕ) :
    bic W m n a (b+1) = ∑ y, n y * bic W (tilt W m y) n a b := by
  rw [bic_swap hs, bic_succ_left]
  exact sum_congr rfl fun y _ => congrArg _ (bic_swap hs n (tilt W m y) b a)

theorem bic_zero_left (W : Matrix S S ℝ) (m n : S → ℝ) (b : ℕ) :
    bic W m n 0 b = (∑ y, n y) ^ b := by
  simp [bic]

theorem bic_one_left (W : Matrix S S ℝ) (m n : S → ℝ) (b : ℕ) :
    bic W m n 1 b = ∑ x, m x * (∑ y, n y * W x y) ^ b := by
  rw [bic_succ_left W m n 0 b]
  simp only [bic_zero_left, tilt]

end Cubic
