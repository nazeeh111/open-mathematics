import IntegralStep
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Binary input, triangular pivots, diagonal and row divisibility. -/
namespace PrefixBound
open Polynomial Matrix Finset
open scoped Matrix
set_option maxHeartbeats 190000
set_option Elab.async false
noncomputable section
variable {n p d : ℕ} {A B : ℤ[X]}

def Signs (n : ℕ) (A : ℤ[X]) :=
  ∀ i : ℕ, i<n → A.coeff i=1 ∨ A.coeff i= -1

def concatRows (n : ℕ) (A B : ℤ[X]) : Rect n (Fin n ⊕ Fin n) :=
  Matrix.of fun i => Sum.elim (toe n A i) (toe n B i)

lemma corners (signs : Signs n A) (B : ℤ[X]) :
    Pivots (concatRows n A B) Sum.inl := by
  constructor
  · intro i
    have h:=signs 0 (Nat.zero_lt_of_lt i.isLt)
    simp only [concatRows, of_apply, Sum.elim_inl, toe_apply,
               if_pos (le_refl _),Nat.sub_self]
    rcases h with a|a <;> rw [a] <;> decide
  · intro i j hij
    simp only [concatRows, of_apply, Sum.elim_inl, toe_apply,
               if_neg (show ¬ j.val ≤ i.val by omega)]

lemma concat_gram (n : ℕ) (A B : ℤ[X]) :
    rows (concatRows n A B) = paired n A B := by
  ext i j
  rw [rows,Matrix.mul_apply,Fintype.sum_sum_type,paired,Matrix.add_apply,
    Matrix.mul_apply,Matrix.mul_apply]
  rfl

#print axioms concat_gram
end
end PrefixBound
