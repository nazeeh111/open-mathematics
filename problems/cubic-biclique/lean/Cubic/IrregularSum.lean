import Cubic.IrregularValues

/-!
Tie the small integer contractions to the original partition functions.
The leaf sums use the full degrees at all three vertices of the triangle.
-/
noncomputable section
namespace Cubic.Irregular
open Finset

private lemma six_cast (f : Fin 6 → ℕ) :
    (six f : ℝ) = ∑ i, (f i : ℝ) := by
  simp [six,Fin.sum_univ_succ,add_assoc]

private lemma edges (f : Fin 6 × Fin 6 → ℝ) :
    (∏ e ∈ G, f e) =
      f (0,1) * f (1,2) * f (0,2) * f (3,1) * f (4,2) * f (5,2) := by
  simp [G,mul_assoc]

private lemma assignments {n : ℕ} (F : (Fin (n+1) → Fin 6) → ℝ) :
    (∑ x, F x) = ∑ i, ∑ xs : Fin n → Fin 6, F (Fin.cons i xs) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 6)).sum_comp, Fintype.sum_prod_type]
  rfl

private lemma leaves (x y : Fin 6) (u : ℝ) :
    (∑ p, ∑ q, ∑ r, u * M p x * M q y * M r y) =
      u * (∑ p, M x p) * (∑ q, M y q) ^ 2 := by
  simp only [← mul_sum,← sum_mul,pow_two]
  rw [show (∑ p, M p x) = ∑ p, M x p from sum_congr rfl fun p _ => symmetric p x,
      show (∑ p, M p y) = ∑ p, M y p from sum_congr rfl fun p _ => symmetric p y,
      mul_assoc _ (∑ p, M y p)]

theorem graph_value : Z G M = (z : ℝ) := by
  simp only [Z,part,prod_const_one,one_mul,edges]
  simp only [assignments,Fintype.sum_unique,Fin.cons_zero,Fin.cons_succ,
    show (1 : Fin 6) = Fin.succ 0 from rfl,show (2 : Fin 6) = Fin.succ 1 from rfl,
    show (3 : Fin 6) = Fin.succ 2 from rfl,show (4 : Fin 6) = Fin.succ 3 from rfl,
    show (5 : Fin 6) = Fin.succ 4 from rfl]
  simp only [z,six_cast,Nat.cast_mul,Nat.cast_pow]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact leaves j k (M i j * M j k * M i k)

theorem one_value (s : ℕ) : Z (bip 1 s) M = (k₁ s : ℝ) := by
  rw [bip_part,bic_one_left]
  simp only [k₁,six_cast,Nat.cast_pow,one_mul]
  rfl

theorem two_value (s : ℕ) : Z (bip 2 s) M = (k₂ s : ℝ) := by
  rw [bip_part,bic_succ_left _ _ _ 1]
  simp only [bic_one_left,k₂,six_cast,Nat.cast_pow,Nat.cast_mul,tilt,one_mul]
  rfl

theorem three_value (s : ℕ) : Z (bip 3 s) M = (k₃ s : ℝ) := by
  rw [bip_part,bic_succ_left _ _ _ 2]
  simp only [bic_succ_left M _ _ 1,bic_one_left,k₃,six_cast,Nat.cast_pow,Nat.cast_mul,tilt,one_mul]
  rfl

theorem comparison_value : comparison = (P : ℝ) := by
  unfold comparison
  rw [edges]
  change Z (bip 2 3) M ^ 4 * Z (bip 3 4) M ^ 2 * Z (bip 2 4) M ^ 3 *
    Z (bip 1 3) M ^ 8 * Z (bip 1 4) M ^ 6 * Z (bip 1 4) M ^ 6 = _
  rw [mul_assoc _ (_ ^ 6), ← pow_add]
  simp only [P,Nat.cast_mul,Nat.cast_pow,one_value,two_value,three_value]

/-- The ratio in Section 6 lies in exactly the claimed interval. -/
theorem excess : 0 < comparison ∧
    2008 ≤ 2 ^ 135 * (Z G M ^ 24 / comparison - 1) ∧
    2 ^ 135 * (Z G M ^ 24 / comparison - 1) < 2009 := by
  rw [comparison_value,graph_value]
  have h : (0 : ℝ) < P ∧ (2 ^ 135 + 2008) * P ≤ (2 : ℝ) ^ 135 * (z : ℝ) ^ 24 ∧
      (2 : ℝ) ^ 135 * (z : ℝ) ^ 24 < (2 ^ 135 + 2009) * P := by
    exact_mod_cast arithmetic
  rw [div_sub_one h.1.ne',← mul_div_assoc,le_div_iff₀ h.1,div_lt_iff₀ h.1]
  exact ⟨h.1, by linarith only [h.2.1], by linarith only [h.2.2]⟩

theorem reversal : comparison < Z G M ^ 24 := by
  obtain ⟨hp,h,_⟩ := excess
  exact (one_lt_div hp).mp (by linarith only [h])

end Cubic.Irregular
