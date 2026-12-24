import Cubic.Realization

/-! Pass from a discount for the normalized model to the original
partition sum. This part only requires the pointwise factorization. -/
noncomputable section
namespace Cubic
open Finset
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
  {E : Edges V} {H W : Matrix S S ℝ} {a : S → ℝ} {c : ℝ}

omit [Fintype V] [DecidableEq V] [Fintype S] in
theorem varies_of_nonfactor (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i j, H i j = c * a i * a j * W i j)
    (hr : ¬ ∀ i j, H i j = c * a i * a j) : Varies W (fun i => a i ^ 3) := by
  by_contra h
  apply hr
  intro i j
  rw [hf]
  rcases (ha i).eq_or_lt with hi | hi
  · rw [← hi,mul_zero,zero_mul,zero_mul]
  rcases (ha j).eq_or_lt with hj | hj
  · rw [← hj,mul_zero,zero_mul]
  have hw : W i j = 1 := by
    by_contra hx
    exact h ⟨i,j,pow_pos hi 3,pow_pos hj 3,hx⟩
  rw [hw,mul_one]

theorem Z_nonneg (E : Edges V) (hn : ∀ i j, 0 ≤ H i j) : 0 ≤ Z E H :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => zero_le_one)
    (prod_nonneg fun _ _ => hn _ _)

theorem root_six {x y z : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hb : x ^ 6 ≤ z ^ 6 * y ^ n) :
    x ≤ z * y ^ ((n : ℝ) / 6) := by
  apply (pow_le_pow_iff_left₀ hx (mul_nonneg hz (Real.rpow_nonneg hy _))
    (show (6 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast hy, Nat.cast_ofNat,
    div_mul_cancel₀ _ (show (6 : ℝ) ≠ 0 by norm_num), Real.rpow_natCast]
  exact hb

variable [DecidableEq S]

theorem counting_discount (hn : ∀ i j, 0 ≤ H i j) (hc : 0 < c)
    (hf : ∀ i j, H i j = c * a i * a j * W i j) (h : Normal W (fun i => a i ^ 3))
    {b : ℝ} (hb : 2 / 9 ≤ b)
    (hw : (∑ x, a x ^ 3 * wheel W (fun i => a i ^ 3) x) ≤ K W (fun i => a i ^ 3) ^ b)
    (he : E.Simple) (h3 : E.CubicGraph) :
    Z E H ≤ eta (K W (fun i => a i ^ 3)) b ^ E.triangles.card *
      Z K33 H ^ ((Fintype.card V : ℝ) / 6) := by
  apply root_six (Z_nonneg _ hn) (Z_nonneg _ hn)
    (pow_nonneg (eta_pos (zero_lt_one.trans_le (one_le_K h)) b).le _)
  rw [Z_K33]
  exact transport he h3 hc hf (regular_discount h hb hw he h3)

end Cubic
