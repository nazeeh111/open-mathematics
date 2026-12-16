import Specialization

/-! Frobenius inversion and the degree of a monomial fibre. -/
namespace ArrayDivision
open Polynomial OddRectangle
noncomputable section
set_option maxHeartbeats 2200000
local notation "F" => ZMod 2

variable {K : Type*} [CommRing K]

private theorem powerSum (h : (2:K)=0) (k n : ℕ) (v : ℕ → K) :
    (∑ i ∈ Finset.range n, v i)^(2^k) =
    ∑ i ∈ Finset.range n, (v i)^(2^k) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_mul]
    have z : (∑ i ∈ Finset.range n, v i)^2 = ∑ i ∈ Finset.range n, (v i)^2 := by
      clear ih
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,add_sq,ih,h,zero_mul,zero_mul,add_zero,Finset.sum_range_succ]
    rw [z,ih]
    simp only [pow_mul]

private theorem expression (ev : R →+* K) (p : R) {d : ℕ} (deg : p.natDegree≤d) :
    ev p=∑ i ∈ Finset.range (d+1), ev (C (p.coeff i))*ev X ^ i := by
  conv => lhs; rw [as_sum_range_C_mul_X_pow p]
  rw [map_sum]
  simp only [map_mul,map_pow]
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro i _ hi
  rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega),map_zero,map_zero,zero_mul]

theorem reverse_value (ev : R →+* K) {k d : ℕ} (inv : ev X * (ev X)^(2^k)=1)
    (p : R) (deg : p.natDegree≤d) :
    ev (reflect d p)=(ev X)^d*(ev p)^(2^k) := by
  have even : (2:K)=0 := by rw [←map_ofNat ev 2,twoR,map_zero]
  have bound : (reflect d p).natDegree≤d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_reflect,show revAt d i=i by simp [revAt,not_le_of_gt hi]]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [expression ev _ bound,expression ev _ deg,powerSum even,Finset.mul_sum]
  rw [←Finset.sum_range_reflect (fun i => ev (C ((reflect d p).coeff i))*ev X^i)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [Finset.mem_range] at hi
  have h : d-i+i=d := by omega
  have e : ev X ^ d * (ev X ^ i)^(2^k)=ev X ^ (d-i) := by
    conv => lhs; lhs; rw [←h,pow_add]
    rw [mul_assoc,←pow_mul,mul_comm i, pow_mul,←mul_pow,inv,one_pow,mul_one]
  rw [Nat.add_sub_cancel,coeff_reflect,revAt_le (by omega),show d-(d-i)=i by omega,
    mul_pow,←mul_assoc,mul_comm (ev X^d),mul_assoc,e]
  have binary : ∀ x:F, x=0 ∨ x=1 := by decide +kernel
  rcases binary (p.coeff i) with u|u
  · rw [u,map_zero,map_zero,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))]
  · rw [u,map_one,map_one,one_pow]

theorem centered {k d g : ℕ} (ev : R →+* K) (inv : ev X * (ev X)^(2^k)=1)
    (b : Box) (size : Width d g b)
    (sym : ∀ j≤g, ev (b.coeff (g-j))=ev (reflect d (b.coeff j)))
    (i : ℕ) (hi : i≤g) (a : K) (ha : a≠0)
    (atRoot : b.map ev=C a * X^i) : 2*i=g := by
  have hit : ev (b.coeff i)≠0 := by
    rw [←coeff_map,atRoot,coeff_C_mul_X_pow,if_pos rfl]; exact ha
  have pal := sym (g-i) (by omega)
  rw [show g-(g-i)=i by omega,reverse_value ev inv _ (size.2 _)] at pal
  by_contra h
  have z : ev (b.coeff (g-i))=0 := by
    rw [←coeff_map,atRoot,coeff_C_mul_X_pow,if_neg (by omega)]
  rw [z,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0)),mul_zero] at pal
  exact hit pal

#print axioms centered
end
end ArrayDivision
