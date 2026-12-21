import Direct.FanFace
import Direct.FanCentral

/-! An explicit lower bound for the contribution of a gate with given threshold. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

theorem square_bound {m n a c k : ℕ} {B : ℝ} (_hB : 0 ≤ B)
    (h : envelope (m+n) a c k B) {l j : ℕ} (size : c + m = l+1)
    (rk : k = j+1) :
    (l.choose j : ℝ)^2 * (3/4 : ℝ)^m ≤ B^2 := by
  have h1 := balanced_box (m := m) (n := n) (by omega) h
  rw [size,rk,gap_abs] at h1
  have h2 := pow_le_pow_left₀ (mul_nonneg (volume_pos _) (by positivity)) h1 2
  rw [mul_pow,vol_square,mul_comm] at h2
  exact h2

theorem block_cost {s a c q : ℕ} {B : ℝ}
    (h : envelope s a c (q+1) B) (size : 2*q+1 ≤ c+s)
    (base : c = 0 → 2 ≤ B^2) (pos : 0 ≤ B) :
    (2:ℝ)^q ≤ B^2 := by
  by_cases big : 2*q+1 ≤ c
  · obtain ⟨l,e⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
    have h1 := square_bound (m := 0) (n := s) pos (by simpa only [Nat.zero_add] using h) (j := q) (l := l)
      (c := c) (a := a) (k := q+1) (by omega) rfl
    simp only [pow_zero,mul_one] at h1
    refine (middle q).trans (le_trans ?_ h1)
    exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3:ℝ)/4 ≤ 1))).trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.choose_le_choose q (show 2*q ≤ l by omega)) 2)
  let m := 2*q+1-c
  let n := s-m
  have add : m+n = s := by dsimp [m,n];omega
  have h1 := square_bound (m := m) (n := n) (a := a) (c := c) (k := q+1)
    pos (by rwa [add]) (l := 2*q) (j := q) (by dsimp [m];omega) rfl
  by_cases e : c = 0
  · have em : m = 2*q+1 := by dsimp [m];omega
    rw [em] at h1
    by_cases small : 2 ≤ q
    · exact (middle_extra small).trans h1
    exact (show (2:ℝ)^q ≤ 2 by
      simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show q ≤ 1 by omega)).trans (base e)
  have rel : (3/4:ℝ)^(2*q) ≤ (3/4:ℝ)^m := pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (by dsimp [m];omega)
  exact (middle q).trans ((mul_le_mul_of_nonneg_left rel (sq_nonneg _)).trans h1)

end Direct.Fan
