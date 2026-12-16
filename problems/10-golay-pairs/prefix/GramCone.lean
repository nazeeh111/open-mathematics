import UniquePrefix
import Mathlib.Data.Matrix.Basic

/-! Triangular multiplication and the vanishing part of the
prefix Gram matrix of a reciprocal pair. -/
namespace PrefixBound
open Polynomial Finset
open scoped Matrix
set_option maxHeartbeats 2400000
set_option Elab.async false
noncomputable section
variable {R : Type*} [CommRing R] {d n : ℕ}

def toe (n : ℕ) (a : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => if k.val≤i.val then a.coeff (i.val-k.val) else 0

@[simp] lemma toe_apply (a : R[X]) (i k : Fin n) :
    toe n a i k = if k.val≤i.val then a.coeff (i.val-k.val) else 0 := rfl

@[simp] lemma toe_mul (a b : R[X]) :
    toe n (a*b)=toe n a * toe n b := by
  ext i j
  rw [Matrix.mul_apply, toe_apply]
  split_ifs with h
  · let S := univ.filter fun k : Fin n => j.val≤k.val ∧ k.val≤i.val
    have cut : (∑ k : Fin n, toe n a i k * toe n b k j) =
        ∑ k ∈ S, toe n a i k * toe n b k j := by
      symm
      apply sum_subset (filter_subset _ _)
      intro k _ hk
      simp only [S,mem_filter,mem_univ,true_and] at hk
      rw [toe_apply,toe_apply]
      split_ifs <;> first | omega | simp
    rw [cut,coeff_mul]
    symm
    refine sum_bij (fun k _ => (i.val-k.val,k.val-j.val)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S,mem_filter,mem_univ,true_and] at hk
      rw [mem_antidiagonal]
      dsimp
      omega
    · intro k hk l hl eq
      simp only [S,mem_filter,mem_univ,true_and,Prod.mk.injEq] at *
      exact Fin.ext (by omega)
    · rintro ⟨x,y⟩ hxy
      rw [mem_antidiagonal] at hxy
      change x+y = i.val-j.val at hxy
      refine ⟨⟨j.val+y,by omega⟩,by simp only [S,mem_filter,mem_univ,true_and];omega,?_⟩
      simp only [Prod.mk.injEq]
      omega
    · intro k hk
      simp only [S,mem_filter,mem_univ,true_and] at hk
      rw [toe_apply,toe_apply, if_pos hk.2, if_pos hk.1]
  · symm
    apply sum_eq_zero
    intro k _
    rw [toe_apply,toe_apply]
    split_ifs <;> first | omega | simp

lemma toe_reflect {K : Type*} [CommRing K] {a : K[X]} (ha : a.natDegree ≤ d) (i j : Fin n)
    (hi : d≤i.val) :
    (toe n a * (toe n a)ᵀ) i j =
      (toe n (reflect d a) * (toe n (reflect d a))ᵀ) i j := by
  let S:=univ.filter fun k : Fin n =>
    k.val≤i.val ∧ k.val≤j.val ∧ i.val-k.val≤d ∧ j.val-k.val≤d
  have cut (b : K[X]) (hb : b.natDegree≤d) :
      (toe n b * (toe n b)ᵀ) i j =
         ∑ k∈S, b.coeff (i.val-k.val)*b.coeff (j.val-k.val) := by
    rw [Matrix.mul_apply]
    symm
    trans ∑ k∈S, toe n b i k * (toe n b)ᵀ k j
    · apply sum_congr rfl
      intro k hk
      simp only [S,mem_filter,mem_univ,true_and] at hk
      rw [Matrix.transpose_apply,toe_apply,toe_apply,if_pos hk.1,if_pos hk.2.1]
    · apply sum_subset (filter_subset _ _)
      intro k _ hk
      simp only [S,mem_filter,mem_univ,true_and] at hk
      rw [Matrix.transpose_apply,toe_apply,toe_apply]
      split_ifs with a1 a2
      · by_cases u : i.val-k.val≤d
        · rw [coeff_eq_zero_of_natDegree_lt (show b.natDegree<j.val-k.val by omega), mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (show b.natDegree<i.val-k.val by omega), zero_mul]
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  rw [cut a ha,cut (reflect d a) (refl_size ha)]
  let t (k : Fin n) (h : k∈S) : Fin n := ⟨i.val+j.val-d-k.val,by
    simp only [S,mem_filter,mem_univ,true_and] at h
    omega⟩
  have toS (k : Fin n) (h : k∈S) : t k h ∈ S := by
    have hk:=h
    simp only [S,mem_filter,mem_univ,true_and] at hk
    simp only [S,t,mem_filter,mem_univ,true_and]
    omega
  have twice (k : Fin n) (h : k∈S) : t (t k h) (toS k h)=k := by
    apply Fin.ext
    simp only [t]
    simp only [S,mem_filter,mem_univ,true_and] at h
    omega
  refine sum_bij' t t toS toS twice twice ?_
  intro k h
  have hh:=toS k h
  have h0:=h
  simp only [S,mem_filter,mem_univ,true_and] at h0 hh
  rw [coeff_reflect,coeff_reflect,revAt_le hh.2.2.1,revAt_le hh.2.2.2]
  have left : d-(i.val-(t k h).val) = j.val-k.val := by simp only [t];omega
  have right : d-(j.val-(t k h).val) = i.val-k.val := by simp only [t];omega
  rw [left,right,mul_comm]

#print axioms toe_mul
#print axioms toe_reflect
end
end PrefixBound
