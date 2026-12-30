import Direct.PolyWaveBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-!
# Alternation by iterating a quadratic map

The map `t ↦ 4t(1-t)` fixes zero and has slope four there. Applying it once
to a polynomial doubles the number of intervals between its alternating
extrema. Each old endpoint goes to zero, while every crossing of the level
one half goes to one. This constructs the comparison polynomials used in
the endpoint estimate without any trigonometric identities.
-/

open Polynomial
namespace Direct.PolySign

/-- The `k`-fold iterate of the quadratic map, starting with the identity. -/
noncomputable def wave : ℕ → Polynomial ℝ
  | 0 => X
  | k + 1 => C 4 * (wave k * (1 - wave k))

theorem wave_eval_succ (k : ℕ) (x : ℝ) :
    (wave (k + 1)).eval x = 4 * ((wave k).eval x * (1 - (wave k).eval x)) := by
  rw [wave, eval_mul, eval_C, eval_mul, eval_sub, eval_one]

theorem wave_eval_zero (k : ℕ) : (wave k).eval 0 = 0 := by
  induction k with
  | zero => simp [wave]
  | succ k ih => simp [wave_eval_succ, ih]

theorem wave_degree (k : ℕ) : (wave k).natDegree ≤ 2 ^ k := by
  induction k with
  | zero => simp [wave]
  | succ k ih =>
    rw [wave, pow_succ, mul_two]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le ih ?_)
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ih)

theorem wave_coeff_one (k : ℕ) : (wave k).coeff 1 = (4 : ℝ) ^ k := by
  induction k with
  | zero => simp [wave]
  | succ k ih =>
    rw [wave, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ, pow_succ']
    simp [coeff_zero_eq_eval_zero, wave_eval_zero, ih]

theorem wave_range (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ (wave k).eval x ∧ (wave k).eval x ≤ 1 := by
  induction k with
  | zero => simpa [wave] using And.intro hx hx'
  | succ k ih =>
    rw [wave_eval_succ]
    refine ⟨mul_nonneg (by norm_num) (mul_nonneg ih.1 (sub_nonneg.mpr ih.2)), ?_⟩
    nlinarith only [sq_nonneg (2 * (wave k).eval x - 1)]

private theorem wave_points (k : ℕ) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ (∀ i < 2 ^ k, a i < a (i + 1)) ∧ a (2 ^ k) ≤ 1 ∧
      ∀ i ≤ 2 ^ k, (wave k).eval (a i) = if Even i then 0 else 1 := by
  induction k with
  | zero =>
    refine ⟨fun i => i, by simp, ?_, by simp, ?_⟩
    · intro i _
      simp
    · intro i hi
      rw [pow_zero] at hi
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> simp [wave]
  | succ k ih =>
    obtain ⟨a, ha, hstep, hend, hval⟩ := ih
    have crossing (i : ℕ) (hi : i < 2 ^ k) :
        ∃ x ∈ Set.Ioo (a i) (a (i + 1)), (wave k).eval x = 1 / 2 := by
      have hc := (wave_eval_continuous (wave k)).continuousOn (s := Set.Icc (a i) (a (i + 1)))
      by_cases he : Even i
      · apply intermediate_value_Ioo (hstep i hi).le hc
        norm_num [Set.mem_Ioo, hval i hi.le, hval (i + 1) hi, Nat.even_add_one, he]
      · apply intermediate_value_Ioo' (hstep i hi).le hc
        norm_num [Set.mem_Ioo, hval i hi.le, hval (i + 1) hi, Nat.even_add_one, he]
    choose! b hb half using crossing
    let c (i : ℕ) := if Even i then a (i / 2) else b (i / 2)
    have ce (j : ℕ) : c (2 * j) = a j := by simp [c, even_two_mul]
    have co (j : ℕ) : c (2 * j + 1) = b j := by
      simp [c, Nat.even_add_one, even_two_mul, show (2 * j + 1) / 2 = j by omega]
    rw [pow_succ']
    refine ⟨c, by simp [c, ha], ?_, by rw [ce]; exact hend, ?_⟩
    · intro i hi
      by_cases he : Even i
      · obtain ⟨j, hj⟩ := he
        rw [show i = 2 * j by omega, ce, co]
        exact (hb j (by omega)).1
      · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp he
        rw [hj, co, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, ce]
        exact (hb j (by omega)).2
    · intro i hi
      rw [wave_eval_succ]
      by_cases he : Even i
      · rw [if_pos he]
        obtain ⟨j, hj⟩ := he
        rw [show i = 2 * j by omega, ce, hval j (by omega)]
        split <;> norm_num
      · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp he
        rw [if_neg he, hj, co, half j (by omega)]
        norm_num

/-- A polynomial alternating between zero and one on `2^k` intervals, with
initial slope the square of that interval count. -/
theorem wave_exists (k : ℕ) :
    ∃ (p : Polynomial ℝ) (a : ℕ → ℝ), p.natDegree ≤ 2 ^ k ∧ p.coeff 1 = (4 : ℝ) ^ k ∧
      a 0 = 0 ∧ (∀ i < 2 ^ k, a i < a (i + 1)) ∧ a (2 ^ k) ≤ 1 ∧
      ∀ i ≤ 2 ^ k, p.eval (a i) = if Even i then 0 else 1 := by
  obtain ⟨a, ha⟩ := wave_points k
  exact ⟨wave k, a, wave_degree k, wave_coeff_one k, ha⟩

end Direct.PolySign
