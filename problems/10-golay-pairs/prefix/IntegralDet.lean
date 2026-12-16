import IntegralStep
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A Gram determinant estimate over the integers.  The triangular pivot
hypothesis is available directly from initial segments of a sign row. -/
namespace PrefixBound
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 2200000
set_option Elab.async false
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

lemma corner (A : Sq (n+1)) (h : ∀ i : Fin n, A 0 i.succ=0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,h,
    mul_zero,zero_mul,sum_const_zero,add_zero]

lemma triangular {A : Sq n} (lower : ∀ i j, i<j → A i j=0) :
    A.det = ∏ i, A i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [corner A (fun i => lower 0 i.succ (Fin.succ_pos i)),Fin.prod_univ_succ]
    rw [ih (A:=A.submatrix Fin.succ Fin.succ)
      (fun i j hij => lower i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))]
    rfl

lemma pivot_det (U : Rect (n+1) ι) : (pivot U).det=(rows U 0 0)^n := by
  have lower : ∀ i j, i<j → pivot U i j=0 := by
    intro i j h
    have nz : j≠0 := by
      intro e
      subst j
      exact (not_lt_of_ge (Fin.zero_le i)) h
    simp [pivot,nz,ne_of_lt h]
  rw [triangular lower,Fin.prod_univ_succ]
  simp [pivot]

lemma exchange_det (U : Rect (n+1) ι) :
    ((rows U 0 0)^2)^n * (rows U).det = rows U 0 0 * (rows (reduced U)).det := by
  have iden := corner _ (row_orthogonal U)
  rw [pivot_corner,pivot_reduced] at iden
  have rearrange : rows (pivot U * U) = pivot U * rows U * (pivot U)ᵀ := by
    simp only [rows,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [rearrange,det_mul,det_mul,det_transpose,pivot_det] at iden
  rw [←iden,←pow_mul,Nat.mul_comm 2 n,pow_mul]
  ring

theorem hadamard {U : Rect n ι} {p : Fin n → ι} (hp : Pivots U p) :
    0 < (rows U).det ∧ (rows U).det  ≤  ∏ i, rows U i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step:=next_pivots U hp
    have a := row_pos hp 0
    obtain ⟨pos,bound⟩ := ih step
    have power : 0 < ((rows U 0 0)^2)^n := pow_pos (pow_pos a _) _
    have estimate :
        (∏ i, rows (reduced U) i i)  ≤
          ((rows U 0 0)^2)^n * ∏ i : Fin n, rows U i.succ i.succ := by
      trans ∏ i : Fin n, (rows U 0 0)^2 * rows U i.succ i.succ
      · apply Finset.prod_le_prod (fun i _ => (row_pos step i).le)
        intro i _
        rw [reduced_diag]
        exact sub_le_self _ (mul_nonneg a.le (sq_nonneg _))
      · rw [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin]
    constructor
    · refine lt_of_mul_lt_mul_left ?_ power.le
      rw [mul_zero,exchange_det]
      exact mul_pos a pos
    · refine le_of_mul_le_mul_left ?_ power
      rw [exchange_det,Fin.prod_univ_succ,mul_left_comm (((rows U 0 0)^2)^n)]
      exact mul_le_mul_of_nonneg_left (bound.trans estimate) a.le

lemma divide {p d : ℕ} (A : Sq n)
    (h : ∀ i j : Fin n, d ≤ i.val → (p:ℤ) ∣ A i j) : (p:ℤ)^(n-d) ∣ A.det := by
  let r (i : Fin n) : ℤ := if d ≤ i.val then p else 1
  have ex (i j : Fin n) : ∃ b, A i j=r i * b := by
    by_cases k : d ≤ i.val
    · simpa only [r,if_pos k] using (h i j k)
    · exact ⟨A i j,by simp [r,k]⟩
  choose B hB using ex
  have e : (∏ i, r i)=(p:ℤ)^(n-d) := by
    change (∏ i : Fin n, if d ≤ i.val then (p:ℤ) else 1)=(p:ℤ)^(n-d)
    rw [Fin.prod_univ_eq_prod_range (fun i => if d ≤ i then (p:ℤ) else 1)]
    suffices ∀ k, (∏ i ∈ range k, if d ≤ i then (p:ℤ) else 1)=(p:ℤ)^(k-d) from this n
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ,ih]
      by_cases k0 : d ≤ k
      · rw [if_pos k0,show k+1-d=k-d+1 by omega,pow_succ]
      · rw [if_neg k0,show k+1-d=0 by omega,show k-d=0 by omega,pow_zero,mul_one]
  let C : Sq n := Matrix.of B
  have eq : A=Matrix.of (fun i j => r i * C i j) := by
    ext i j
    exact hB i j
  rw [eq,det_mul_column,e]
  exact dvd_mul_right _ _

#print axioms hadamard
#print axioms divide
end
end PrefixBound
