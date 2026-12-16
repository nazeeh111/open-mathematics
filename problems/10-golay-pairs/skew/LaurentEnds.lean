import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Group.Int

/-! Divisors of a nonzero constant have a single occupied site. -/
open Finset
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false

variable {K : Type*} [CommRing K] [IsDomain K]
abbrev Lr (K : Type*) [CommRing K] := AddMonoidAlgebra K ℤ

omit [IsDomain K] in
lemma left_coeff (f g : Lr K) (j : ℤ) :
    (f*g) j = f.sum (fun k v => v*g (j-k)) := by
  classical
  rw [AddMonoidAlgebra.mul_apply,Finsupp.sum,Finsupp.sum]
  apply sum_congr rfl
  intro i hi
  rw [Finsupp.sum, Finset.sum_eq_single (j-i)]
  · simp
  · intro k _ hk; simp [show i+k≠j by omega]
  · intro hk
    simp [show g (j-i)=0 by simpa using hk]

lemma divisor_site {x y : Lr K} {c : K} (hc : c ≠ 0)
    (h : x*y=Finsupp.single 0 c) :
    ∃ (i : ℤ) (r : K), x=Finsupp.single i r := by
  have key {i j : ℤ} (hi : i∈x.support) (hj : j∈y.support)
      (hu : UniqueAdd x.support y.support i j) : i+j=0 := by
    have a := AddMonoidAlgebra.mul_apply_add_eq_mul_of_uniqueAdd (f:=x) (g:=y) hu
    rw [h] at a
    by_contra bad
    apply mul_ne_zero (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj)
    rw [←a,Finsupp.single_eq_of_ne (Ne.symm bad)]
  have hxy : x*y≠0 := by rw [h]; simp [hc]
  have hx := Finsupp.support_nonempty_iff.mpr (left_ne_zero_of_mul hxy)
  have hy := Finsupp.support_nonempty_iff.mpr (right_ne_zero_of_mul hxy)
  have lo := key (min'_mem _ hx) (min'_mem _ hy) (by
    intro i j hi hj hh
    have a:=min'_le _ i hi
    have b:=min'_le _ j hj
    omega)
  have high := key (max'_mem _ hx) (max'_mem _ hy) (by
    intro i j hi hj hh
    have a:=le_max' _ i hi
    have b:=le_max' _ j hj
    omega)
  refine ⟨x.support.min' hx,x (x.support.min' hx),?_⟩
  ext i
  by_cases hh : i=x.support.min' hx
  · simp [hh]
  rw [Finsupp.single_eq_of_ne (Ne.symm hh)]
  by_contra hn
  have hi := Finsupp.mem_support_iff.mpr hn
  have a:=min'_le _ i hi
  have b:=le_max' _ i hi
  have c:=min'_le _ _ (max'_mem _ hy)
  omega

lemma unit_site {x : Lr K} (hx : IsUnit x) :
    ∃ (i : ℤ) (c : K), x=Finsupp.single i c ∧ c ≠ 0 := by
  obtain ⟨y,hy⟩ := hx.exists_right_inv
  obtain ⟨i,c,h⟩ := divisor_site (x:=x) (y:=y) one_ne_zero hy
  exact ⟨i,c,h,fun t => hx.ne_zero (by simp [h,t])⟩

lemma unit_of_divides {x z : Lr K} {m : K} (hm : m ≠ 0)
    (hd : x ∣ (Finsupp.single 0 m : Lr K)) (hz : x ∣ z)
    {i : ℤ} (hi : IsUnit (z i)) : IsUnit x := by
  obtain ⟨y,hy⟩:=hd
  obtain ⟨j,c,hc⟩ := divisor_site hm hy.symm
  obtain ⟨t,ht⟩:=hz
  rw [ht,hc,AddMonoidAlgebra.single_mul_apply] at hi
  have hu : IsUnit c := isUnit_of_mul_isUnit_left hi
  obtain ⟨d,hd⟩:=hu.exists_right_inv
  apply isUnit_of_mul_eq_one x (Finsupp.single (-j) d : Lr K)
  rw [hc,AddMonoidAlgebra.single_mul_single,hd,add_neg_cancel]
  rfl

#print axioms unit_of_divides
end
end GolaySkew
