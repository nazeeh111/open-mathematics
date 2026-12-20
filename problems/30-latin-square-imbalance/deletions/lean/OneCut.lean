import Kernel

/-!
For a matrix whose row and column sums are zero, delete one index,
then double center on the remaining indices. The L1 cost can only
decrease when the deleted diagonal entry is zero.
-/

namespace Balance.OneCut
open Finset
noncomputable section
variable {n : ℕ}

def recentered (B : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (i j : Fin n) := B i j + (d i + d j) / n

lemma mean_piece (d : Fin n → ℝ) (hn : 0 < n) (i : Fin n) :
    (∑ _j : Fin n, d i / n) = d i := by
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hp]

lemma row_zero (B : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (hn : 0 < n) (hd : ∑ i, d i = 0)
    (hb : ∀ i, (∑ j, B i j) = -d i) (i : Fin n) :
    ∑ j, recentered B d i j = 0 := by
  simp only [recentered, add_div, sum_add_distrib, hb, mean_piece d hn]
  simp only [div_eq_mul_inv, ← sum_mul, hd, zero_mul]
  ring

lemma preserved_symm (B : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (h : ∀ i j, B i j = B j i) (i j : Fin n) :
    recentered B d i j = recentered B d j i := by
  unfold recentered
  rw [h i j, add_comm (d i)]

theorem charge (B : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (hn : 0 < n) :
    (∑ i, ∑ j, |recentered B d i j|) ≤
      (∑ i, ∑ j, |B i j|) + 2 * ∑ i, |d i| := by
  have h (i j : Fin n) :
      |recentered B d i j| ≤ |B i j| + |d i| / n + |d j| / n := by
    rw [recentered, add_div, ← add_assoc]
    apply (abs_add_le _ _).trans
    simp only [abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    refine add_le_add ?_ le_rfl
    simpa only [abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] using
      abs_add_le (B i j) (d i / n)
  calc
    _ ≤ ∑ i, ∑ j, (|B i j| + |d i| / n + |d j| / n) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun _i j : Fin n => |d j| / n)]
      simp only [mean_piece (fun i => |d i|) hn]
      ring

theorem test (B : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (hn : 0 < n)
    (T : Fin n → Fin n → ℝ) (hT : ∀ i j, |T i j| ≤ 1) :
    |∑ i, ∑ j, T i j * recentered B d i j| ≤
      (∑ i, ∑ j, |B i j|) + 2 * ∑ i, |d i| := by
  apply le_trans _ (charge B d hn)
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hT i j)

end
end Balance.OneCut
