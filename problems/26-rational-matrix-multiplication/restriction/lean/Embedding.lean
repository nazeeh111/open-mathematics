import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators

namespace SquareEmbedding

variable {n s : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def unit (a b : Fin n) : Square n := Matrix.stdBasisMatrix a b 1

theorem unit_mul (a k l b : Fin n) :
    unit a k * unit l b = if k = l then unit a b else 0 := by
  ext i j
  simp only [unit, Matrix.mul_apply, Matrix.stdBasisMatrix, Matrix.of_apply]
  by_cases h : k = l
  · subst l
    simp [ite_and, ite_mul, mul_ite]
    split_ifs <;> rfl
  · simp only [h, if_false, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro t ht
    by_cases e : k = t
    · subst t
      simp [Ne.symm h, ite_and]
    · simp [e, ite_and]

/-- Rows are indexed by `(k,i,a)` and columns by `(l,j,b)`. -/
theorem coefficient_blocks
    (F : Square n → Matrix (Fin n) (Fin s) ℚ)
    (G : Square n → Matrix (Fin s) (Fin n) ℚ)
    (D : Square n →ₗ[ℚ] Square n)
    (h : ∀ B C, F B * G C = D (B * C))
    (k l i j a b : Fin n) :
    (∑ t : Fin s, F (unit a k) i t * G (unit l b) t j) =
      if k = l then D (unit a b) i j else 0 := by
  change (F (unit a k) * G (unit l b)) i j = _
  rw [h, unit_mul]
  split_ifs <;> simp

/-- An invertible minor of size `m` repeats in all `n` blocks,
forcing at least `m * n` intermediate coordinates. -/
theorem width_of_invertible_minor {m : ℕ}
    (F : Square n → Matrix (Fin n) (Fin s) ℚ)
    (G : Square n → Matrix (Fin s) (Fin n) ℚ)
    (D : Square n →ₗ[ℚ] Square n)
    (h : ∀ B C, F B * G C = D (B * C))
    (i a j b : Fin m → Fin n)
    (H : Matrix (Fin m) (Fin m) ℚ)
    (hH : ∀ u v, H u v = D (unit (a u) (b v)) (i u) (j v))
    (hd : H.det ≠ 0) : m * n ≤ s := by
  let X : Matrix (Fin m × Fin n) (Fin s) ℚ :=
    fun row t => F (unit (a row.1) row.2) (i row.1) t
  let Y : Matrix (Fin s) (Fin m × Fin n) ℚ :=
    fun t col => G (unit col.2 (b col.1)) t (j col.1)
  have hXY : X * Y = Matrix.blockDiagonal (fun _ : Fin n => H) := by
    ext ⟨u, k⟩ ⟨v, l⟩
    simp only [Matrix.mul_apply, X, Y, Matrix.blockDiagonal_apply, hH]
    exact coefficient_blocks F G D h k l (i u) (j v) (a u) (b v)
  let Z := Matrix.blockDiagonal (fun _ : Fin n => H⁻¹)
  have hZX : Z * (X * Y) = 1 := by
    rw [hXY]
    change Matrix.blockDiagonal (fun _ : Fin n => H⁻¹) *
      Matrix.blockDiagonal (fun _ : Fin n => H) = 1
    rw [← Matrix.blockDiagonal_mul, Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hd)]
    exact Matrix.blockDiagonal_one
  have hy : Function.Injective Y.mulVecLin := by
    have hleft : (Z.mulVecLin.comp X.mulVecLin).comp Y.mulVecLin = LinearMap.id := by
      rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, Matrix.mul_assoc, hZX]
      exact Matrix.mulVecLin_one
    have hinv : Function.LeftInverse (Z.mulVecLin.comp X.mulVecLin) Y.mulVecLin := by
      intro w
      exact LinearMap.congr_fun hleft w
    exact hinv.injective
  simpa [Module.finrank_pi, Fintype.card_prod] using
    LinearMap.finrank_le_finrank_of_injective hy

/-- At width at most seven, every two-by-two minor of the realignment vanishes. -/
theorem two_by_two_minor_zero
    (F : Square 4 → Matrix (Fin 4) (Fin s) ℚ)
    (G : Square 4 → Matrix (Fin s) (Fin 4) ℚ)
    (D : Square 4 →ₗ[ℚ] Square 4)
    (h : ∀ B C, F B * G C = D (B * C)) (hs : s ≤ 7)
    (i a j b : Fin 2 → Fin 4) :
    (Matrix.of (fun u v => D (unit (a u) (b v)) (i u) (j v))).det = 0 := by
  by_contra hd
  have hwidth := width_of_invertible_minor F G D h i a j b _ (fun _ _ => rfl) hd
  omega

/-- A nonzero realignment at width at most seven factors as an outer product. -/
theorem realignment_outer_product
    (F : Square 4 → Matrix (Fin 4) (Fin s) ℚ)
    (G : Square 4 → Matrix (Fin s) (Fin 4) ℚ)
    (D : Square 4 →ₗ[ℚ] Square 4)
    (h : ∀ B C, F B * G C = D (B * C)) (hs : s ≤ 7)
    (i₀ a₀ j₀ b₀ : Fin 4) (hp : D (unit a₀ b₀) i₀ j₀ ≠ 0) :
    ∃ P Q : Square 4, ∀ i a j b, D (unit a b) i j = P i a * Q b j := by
  refine ⟨(fun i a => D (unit a b₀) i j₀ / D (unit a₀ b₀) i₀ j₀),
    (fun b j => D (unit a₀ b) i₀ j), ?_⟩
  intro i a j b
  have hminor := two_by_two_minor_zero F G D h hs ![i₀, i] ![a₀, a] ![j₀, j] ![b₀, b]
  rw [Matrix.det_fin_two] at hminor
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hminor
  rw [div_mul_eq_mul_div, eq_div_iff hp]
  simpa only [mul_comm] using sub_eq_zero.mp hminor

#print axioms coefficient_blocks
#print axioms width_of_invertible_minor
#print axioms two_by_two_minor_zero
#print axioms realignment_outer_product

end SquareEmbedding
