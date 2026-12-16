import BinaryReduced
import BinaryMass
import IntegralDet
import Mathlib.Data.Nat.Prime.Basic

/-! Determinantal bound for a binary prefix admitting a reciprocal filter. -/
namespace PrefixBound
open Polynomial Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1800000
set_option Elab.async false
noncomputable section
variable {p n d : ℕ} {A B : ℤ[X]}

theorem det_bound (sa : Signs n A) (sb : Signs n B) :
    0 < (paired n A B).det ∧ (paired n A B).det  ≤  2^n * (n.factorial : ℤ) := by
  have h:=hadamard (corners sa B)
  rw [gram_lengths sa sb,concat_gram] at h
  exact h

theorem from_filter [NeZero p] (hp : Odd p)
    {W : (ZMod p)[X]} {a : ZMod p}
    (sa : Signs n A) (sb : Signs n B)
    (first : A.coeff 0=1) (w0 : W.coeff 0=1) (size : W.natDegree ≤ d)
    (ha : a*a= -1) (eq : reduceTo p B*W=C a*(reduceTo p A*reflect d W)) :
    ∃ D : ℕ, (paired n A B).det = 2^n*(D:ℤ) ∧ 0<D ∧
        p^(n-d) ∣ D ∧ D ≤ n.factorial := by
  obtain ⟨pos,bound⟩:=det_bound sa sb
  obtain ⟨U,lt,diag,h⟩:=lower_rows first w0 size ha eq n
  have u : U.det=1 := by rw [triangular lt]; simp only [diag,prod_const_one]
  have hpdet:=divide _ h
  rw [det_mul,det_mul,det_transpose,u,mul_one,one_mul] at hpdet
  have heven : (2:ℤ)^n ∣ (paired n A B).det := by
    simpa using divide (d:=0) (p:=2) (paired n A B)
      (fun i j _ => by simpa using gram_even sa sb i j)
  let M:=(paired n A B).det.toNat
  have liftM : (M:ℤ)=(paired n A B).det := Int.toNat_of_nonneg pos.le
  rw [←liftM] at hpdet heven pos bound
  have he : 2^n ∣ M := by exact_mod_cast heven
  have hv : p^(n-d) ∣ M := by exact_mod_cast hpdet
  have rel : Nat.Coprime (2^n) (p^(n-d)) :=
    (hp.coprime_two_left.pow_left n).pow_right _
  obtain ⟨k,hk⟩:=rel.mul_dvd_of_dvd_of_dvd he hv
  let D:=p^(n-d)*k
  have split : M=2^n*D := hk.trans (mul_assoc _ _ _)
  have split' : (M:ℤ)=2^n*(D:ℤ) := by exact_mod_cast split
  refine ⟨D,liftM.symm.trans split',?_,dvd_mul_right _ _,?_⟩
  · have z : 0<M := by exact_mod_cast pos
    rw [split] at z
    by_contra h
    have dz : D=0 := by omega
    rw [dz,mul_zero] at z
    omega
  · rw [split'] at bound
    have q:= le_of_mul_le_mul_left bound (pow_pos (by decide : (0:ℤ)<2) n)
    exact_mod_cast q

theorem factorial_bound [NeZero p] (hp : Odd p)
    {W : (ZMod p)[X]} {a : ZMod p}
    (sa : Signs n A) (sb : Signs n B)
    (first : A.coeff 0=1) (w0 : W.coeff 0=1) (size : W.natDegree ≤ d)
    (ha : a*a= -1) (eq : reduceTo p B*W=C a*(reduceTo p A*reflect d W)) :
    p^(n-d)  ≤  n.factorial := by
  obtain ⟨D,_,pos,div,bound⟩:=from_filter hp sa sb first w0 size ha eq
  exact (Nat.le_of_dvd pos div).trans bound

#print axioms from_filter
#print axioms factorial_bound
end
end PrefixBound
