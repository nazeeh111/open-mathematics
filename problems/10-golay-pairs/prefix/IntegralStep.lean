import Vanish
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! One step of integral orthogonalization retaining the
triangular pivots, used in the determinant estimate. -/
namespace PrefixBound
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 2000000
set_option Elab.async false
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]
abbrev Rect (n : ℕ) (ι : Type*) := Matrix (Fin n) ι ℤ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def rows (U : Rect n ι) : Sq n := U * Uᵀ

def Pivots (U : Rect n ι) (p : Fin n → ι) : Prop :=
  (∀ i, U i (p i)≠0) ∧ ∀ i j, i<j → U i (p j)=0

lemma row_pos {U : Rect n ι} {p : Fin n → ι}
    (hp : Pivots U p) (i : Fin n) : 0<rows U i i := by
  rw [rows,Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  apply Finset.sum_pos'
  · intro k _
    exact mul_self_nonneg _
  · refine ⟨p i, mem_univ _, ?_⟩
    exact mul_self_pos.mpr (hp.1 i)

variable (U : Rect (n+1) ι)

def pivot : Sq (n+1) :=
  Matrix.of fun i j => if i=0 then (if j=0 then 1 else 0)
    else if j=0 then -(rows U i 0) else if i=j then rows U 0 0 else 0

def reduced : Rect n ι :=
  Matrix.of fun i k => rows U 0 0 * U i.succ k - rows U i.succ 0 * U 0 k

lemma pivot_zero (k : ι) : (pivot U * U) 0 k = U 0 k := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [pivot]

lemma pivot_succ (i : Fin n) (k : ι) :
    (pivot U * U) i.succ k = reduced U i k := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [pivot, reduced, ite_mul]
  ring

lemma next_pivots {p : Fin (n+1) → ι} (hp : Pivots U p) :
    Pivots (reduced U) (fun k => p k.succ) := by
  constructor
  · intro i
    rw [reduced,of_apply,hp.2 0 i.succ (Fin.succ_pos i),mul_zero,sub_zero]
    exact mul_ne_zero (row_pos hp 0).ne' (hp.1 i.succ)
  · intro i j hij
    rw [reduced,of_apply,hp.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij),
        hp.2 0 j.succ (Fin.succ_pos j),mul_zero,mul_zero,sub_zero]

lemma row_orthogonal (i : Fin n) : rows (pivot U * U) 0 i.succ = 0 := by
  rw [rows,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,pivot_zero,pivot_succ,reduced,of_apply]
  have e (k : ι) : U 0 k * (rows U 0 0 * U i.succ k - rows U i.succ 0 * U 0 k) =
      rows U 0 0 * (U i.succ k*U 0 k)-rows U i.succ 0 * (U 0 k*U 0 k) := by ring
  simp only [e,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [rows, Matrix.mul_apply,Matrix.transpose_apply]
  ring

lemma pivot_corner : rows (pivot U * U) 0 0 = rows U 0 0 := by
  rw [rows, rows,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,pivot_zero]

lemma pivot_reduced :
    (rows (pivot U * U)).submatrix Fin.succ Fin.succ=rows (reduced U) := by
  ext i j
  rw [Matrix.submatrix_apply,rows,rows,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,pivot_succ]

lemma reduced_diag (i : Fin n) :
    rows (reduced U) i i =
      (rows U 0 0)^2 * rows U i.succ i.succ - rows U 0 0 * (rows U i.succ 0)^2 := by
  rw [rows,Matrix.mul_apply]
  simp only [reduced,of_apply,Matrix.transpose_apply]
  have e (k : ι) :
      (rows U 0 0 * U i.succ k - rows U i.succ 0 * U 0 k) *
      (rows U 0 0 * U i.succ k - rows U i.succ 0 * U 0 k) =
      (rows U 0 0)^2 * (U i.succ k*U i.succ k) -
      (2*rows U 0 0*rows U i.succ 0) * (U i.succ k*U 0 k) +
      (rows U i.succ 0)^2 * (U 0 k*U 0 k) := by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [rows, Matrix.mul_apply, Matrix.transpose_apply]
  ring

#print axioms reduced_diag
end
end PrefixBound
