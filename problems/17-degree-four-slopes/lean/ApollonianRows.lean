import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Replay with Lean 4.19.0 and mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run `lake env lean /path/to/ApollonianRows.lean` in a project with the
pinned mathlib and the imported modules built.
-/

set_option autoImplicit false

namespace DegreeFourSlopes.ApollonianRows

open scoped BigOperators Matrix

abbrev Index := Fin 4
abbrev Row (F : Type) := Index → F
abbrev SquareMatrix (F : Type) := Matrix Index Index F

variable {F : Type} [Field F]

def form : SquareMatrix F :=
  fun i j => if i = j then 1 else -1

def basisRow (i : Index) : Row F :=
  fun j => if j = i then 1 else 0

def reflectionRow (i : Index) : Row F :=
  fun j => if j = i then -1 else 2

def rowSum (a : Row F) : F := ∑ j, a j

def pairing (a b : Row F) : F :=
  2 * (∑ j, a j * b j) - rowSum a * rowSum b

theorem pairing_basis (a : Row F) (j : Index) :
    pairing a (basisRow j) = 2 * a j - rowSum a := by
  simp [pairing, basisRow, rowSum, mul_ite]

theorem pairing_perm (a b : Row F) (σ : Equiv.Perm Index) :
    pairing (a ∘ σ) (b ∘ σ) = pairing a b := by
  unfold pairing rowSum
  change 2 * (∑ j, (fun k => a k * b k) (σ j)) -
      (∑ j, a (σ j)) * (∑ j, b (σ j)) = _
  rw [Equiv.sum_comp σ (fun k => a k * b k), Equiv.sum_comp σ a, Equiv.sum_comp σ b]

private theorem first_row_choices (hTwo : (2 : F) ≠ 0) (a : Row F)
    (h1 : 2 * a 1 - rowSum a = -1) (h2 : 2 * a 2 - rowSum a = -1)
    (h3 : 2 * a 3 - rowSum a = -1) (hnorm : pairing a a = 1) :
    a = basisRow 0 ∨ a = reflectionRow 0 := by
  have h21 : a 2 = a 1 := by
    have h : 2 * (a 2 - a 1) = 0 := by linear_combination h2 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hTwo)
  have h31 : a 3 = a 1 := by
    have h : 2 * (a 3 - a 1) = 0 := by linear_combination h3 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hTwo)
  have h0 : a 0 = 1 - a 1 := by
    simp only [rowSum, Fin.sum_univ_four, h21, h31] at h1
    linear_combination -h1
  have hfactor : (2 : F) * 2 * (a 1 * (a 1 - 2)) = 0 := by
    simp only [pairing, rowSum, Fin.sum_univ_four, h0, h21, h31] at hnorm
    linear_combination hnorm
  have hroots := mul_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (mul_ne_zero hTwo hTwo))
  rcases hroots with hzero | htwo
  · left
    funext j
    fin_cases j <;> simp [basisRow, h0, h21, h31, hzero]
  · right
    have htwo' := sub_eq_zero.mp htwo
    funext j
    fin_cases j <;> simp [reflectionRow, h0, h21, h31, htwo']
    ring

/-- A replacement row preserving the norm and all off-diagonal pairings
is either the original standard row or its Descartes reflection. -/
theorem row_choices (hTwo : (2 : F) ≠ 0) (i : Index) (a : Row F)
    (hoff : ∀ j, j ≠ i → pairing a (basisRow j) = -1)
    (hnorm : pairing a a = 1) :
    a = basisRow i ∨ a = reflectionRow i := by
  let σ : Equiv.Perm Index := Equiv.swap 0 i
  have hσ : σ 0 = i := Equiv.swap_apply_left 0 i
  have h (j : Index) (hj : j ≠ 0) : 2 * (a ∘ σ) j - rowSum (a ∘ σ) = -1 := by
    have hj' : σ j ≠ i := fun hEq => hj (σ.injective (hEq.trans hσ.symm))
    have hr := hoff (σ j) hj'
    rw [pairing_basis] at hr
    change 2 * a (σ j) - (∑ k, a (σ k)) = -1
    rw [Equiv.sum_comp σ a]
    exact hr
  have hn : pairing (a ∘ σ) (a ∘ σ) = 1 := by rw [pairing_perm, hnorm]
  rcases first_row_choices hTwo (a ∘ σ) (h 1 (by decide)) (h 2 (by decide))
      (h 3 (by decide)) hn with hb | hr
  · left
    funext j
    have hh := congrFun hb (σ.symm j)
    simpa [basisRow, ← hσ, Equiv.symm_apply_eq] using hh
  · right
    funext j
    have hh := congrFun hr (σ.symm j)
    simpa [reflectionRow, ← hσ, Equiv.symm_apply_eq] using hh

/-- The matrix product is exactly the row pairing for the form 2I−J. -/
theorem matrix_entry_pairing (X : SquareMatrix F) (i j : Index) :
    (X * form * Xᵀ : SquareMatrix F) i j = pairing (X i) (X j) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, form, pairing, rowSum, Fin.sum_univ_four]
  ring

def reflection (i : Index) : SquareMatrix F :=
  fun j => if j = i then reflectionRow i else basisRow j

/-- A form-preserving square matrix agreeing with the identity off row i
is either the identity or the corresponding Descartes reflection. -/
theorem matrix_choices (hTwo : (2 : F) ≠ 0) (X : SquareMatrix F) (i : Index)
    (hFix : ∀ j, j ≠ i → X j = basisRow j)
    (hGram : X * form * Xᵀ = form) :
    X = 1 ∨ X = reflection i := by
  have gram (j : Index) : pairing (X i) (X j) = (form : SquareMatrix F) i j := by
    rw [← matrix_entry_pairing, hGram]
  have hn : pairing (X i) (X i) = 1 := by simpa [form] using gram i
  have hoff (j : Index) (hj : j ≠ i) : pairing (X i) (basisRow j) = -1 := by
    simpa [hFix j hj, form, Ne.symm hj] using gram j
  rcases row_choices hTwo i (X i) hoff hn with hb | hr
  · left
    ext j k
    by_cases hj : j = i
    · subst j
      simp [hb, basisRow, Matrix.one_apply, eq_comm]
    · simp [hFix j hj, basisRow, Matrix.one_apply, eq_comm]
  · right
    funext j
    by_cases hj : j = i
    · subst j
      simp [reflection, hr]
    · simp [reflection, hj, hFix j hj]

/-- Two form-preserving matrices agreeing off row i differ, if at all,
by left multiplication by the reflection for row i. Passing an explicit
two-sided inverse keeps the statement independent of an inverse convention. -/
theorem relative_choices (hTwo : (2 : F) ≠ 0) (M N L : SquareMatrix F) (i : Index)
    (hML : M * L = 1) (hLM : L * M = 1)
    (hM : M * form * Mᵀ = form) (hN : N * form * Nᵀ = form)
    (hRows : ∀ j, j ≠ i → N j = M j) :
    N = M ∨ N = reflection i * M := by
  have hL : L * form * Lᵀ = form := by
    calc
      L * form * Lᵀ = L * (M * form * Mᵀ) * Lᵀ := by rw [hM]
      _ = (L * M) * form * (L * M)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = form := by simp [hLM]
  have hRel : (N * L) * form * (N * L)ᵀ = form := by
    calc
      (N * L) * form * (N * L)ᵀ = N * (L * form * Lᵀ) * Nᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = form := by rw [hL, hN]
  have hfix (j : Index) (hj : j ≠ i) : (N * L) j = basisRow j := by
    funext k
    rw [Matrix.mul_apply, hRows j hj]
    have h := congrFun (congrFun hML j) k
    simpa [Matrix.mul_apply, Matrix.one_apply, basisRow, eq_comm] using h
  have hrecover : (N * L) * M = N := by rw [Matrix.mul_assoc, hLM, Matrix.mul_one]
  rcases matrix_choices hTwo (N * L) i hfix hRel with h | h
  · left
    rw [← hrecover, h, Matrix.one_mul]
  · right
    rw [← hrecover, h]

end DegreeFourSlopes.ApollonianRows

#print axioms DegreeFourSlopes.ApollonianRows.row_choices
#print axioms DegreeFourSlopes.ApollonianRows.matrix_choices

#print axioms DegreeFourSlopes.ApollonianRows.relative_choices
