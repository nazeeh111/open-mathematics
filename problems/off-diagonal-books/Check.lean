import Crossover

namespace TriangleBooks

/-- Epsilon definition of R_n / n → 3. The two inputs are the definition
of the Ramsey threshold and the cited upper theorem, both displayed here. -/
theorem limit_check (R : ℕ → ℕ → ℕ)
    (threshold : ∀ m n : ℕ, 0 < m → 0 < n → ∀ N, R m n ≤ N ↔ Forces N m n)
    (published : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (R ⌈t ^ 3 * n⌉₊ n : ℝ) ≤ (max 3 ((1 + t) ^ 3) + δ) * n)
    (x : ℝ) (hx : 0 < x) (hc : x ^ 3 = 3) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(R ⌊(x - 1) ^ 3 * n⌋₊ n : ℝ) / n - 3| < ε := by
  intro ε hε
  obtain ⟨N, h⟩ := crossover R threshold published x hx hc (ε / 2) (half_pos hε)
  refine ⟨N + 1, ?_⟩
  intro n hn
  obtain ⟨lo, hi⟩ := h n (by omega)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have lower : (3 : ℝ) * n + 7 ≤ (R ⌊(x - 1) ^ 3 * n⌋₊ n : ℝ) := by
    exact_mod_cast lo
  have low : (3 : ℝ) ≤ (R ⌊(x - 1) ^ 3 * n⌋₊ n : ℝ) / n :=
    (le_div_iff₀ hn').mpr (by linarith)
  have high := (div_le_iff₀ hn').mpr hi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

#print axioms tripartite
#print axioms monotone
#print axioms crossover
#print axioms limit_check

end TriangleBooks
