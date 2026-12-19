import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
The arithmetic of the rational path uses only ordered-field identities.
For a nontrivial inverse pair, either the positive representatives
differ by one or their sum equals one. The ray calculation below is
uniform over the length, starting value and prescribed edge values.
-/
namespace Balance.Inversion
noncomputable section

theorem pair_div (c : ℝ) (h : c ≠ -1) :
    1/(1+c) + c/(1+c) = 1 := by
  have hn : 1+c ≠ 0 := by intro z; apply h; linarith
  rw [← add_div, div_self hn]

theorem pair_shape (a b : ℝ) (hs : a+b = 1) :
    |a| + |b| = 1 ∨ |a| = |b| + 1 ∨ |b| = |a| + 1 := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    rcases le_total 0 b with hb|hb
    · exact Or.inl (by rw [abs_of_nonneg hb, hs])
    · exact Or.inr (Or.inl (by rw [abs_of_nonpos hb]; linarith))
  · have hb : 0 ≤ b := by linarith
    rw [abs_of_nonpos ha, abs_of_nonneg hb]
    exact Or.inr (Or.inr (by linarith))

theorem distinct_labels (c : ℝ) (h : c ≠ -1) (h1 : c ≠ 1) :
    |1/(1+c)| ≠ |c/(1+c)| := by
  have hn : 1+c ≠ 0 := by intro z; apply h; linarith
  rw [abs_div,abs_div,abs_one]
  intro he
  have hc := (div_left_inj' (abs_ne_zero.mpr hn)).mp he
  rcases le_total 0 c with hp|hp
  · rw [abs_of_nonneg hp] at hc
    exact h1 hc.symm
  · rw [abs_of_nonpos hp] at hc
    exact h (by linarith)

theorem upper_start (a : ℝ) (ha : 1/2 < a) (hb : a < 1)
    (k : ℕ) (hk : 0 < k) : a ≠ 1 / (k : ℝ) := by
  intro he
  have ht : 0 < (k : ℝ) := by exact_mod_cast hk
  have eq := (eq_div_iff ht.ne').mp he
  by_cases h1 : k = 1
  · rw [h1, Nat.cast_one, mul_one] at eq
    exact hb.ne eq
  · have hl : 2 ≤ k := by omega
    have hl' : 2 ≤ (k : ℝ) := by exact_mod_cast hl
    nlinarith

def ray (b : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => b
  | i+1 => e i - ray b e i

theorem ray_sum (b : ℝ) (e : ℕ → ℝ) (i : ℕ) :
    ray b e i + ray b e (i+1) = e i := by rw [ray]; ring

theorem ray_bound (b C : ℝ) (e : ℕ → ℝ) (h : ∀ i, |e i| ≤ C) (i : ℕ) :
    |ray b e i| ≤ |b| + i*C := by
  induction i with
  | zero => simp [ray]
  | succ j ih =>
    rw [ray]
    refine (abs_sub _ _).trans ((add_le_add (h j) ih).trans ?_)
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

def taper (b : ℝ) (H j : ℕ) : ℝ := (-1 : ℝ)^j * b * (1-(j : ℝ)/H)

theorem taper_endpoints (b : ℝ) (H : ℕ) (h : 0 < H) :
    taper b H 0 = b ∧ taper b H H = 0 := by
  have hn : (H : ℝ) ≠ 0 := by positivity
  simp [taper, hn]

theorem taper_step (b : ℝ) (H j : ℕ) :
    taper b H j + taper b H (j+1) = (-1 : ℝ)^j * b / H := by
  simp only [taper, Nat.cast_succ, pow_succ]
  ring

theorem taper_error (b : ℝ) (H j : ℕ) :
    |taper b H j + taper b H (j+1)| = |b| / H := by
  rw [taper_step, abs_div, abs_mul, abs_pow]
  simp

end
end Balance.Inversion
