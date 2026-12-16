import GaussianPair
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Transfer prime decomposition from Gaussian polynomials to Laurent polynomials. -/
namespace GolaySkew
open Polynomial LaurentPolynomial
set_option maxHeartbeats 3000000
set_option Elab.async false
noncomputable section

private lemma clear_den (x : A) :
    ∃ k : ℕ, ∀ m : ℕ, k ≤ m → ∃ p : Polynomial GaussianInt, toLaurent p = x*T m := by
  obtain ⟨k,p,hp⟩ := exists_T_pow x
  refine ⟨k,?_⟩
  intro m hm
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le hm
  exact ⟨p * X^u,by rw [map_mul,hp,Polynomial.toLaurent_X_pow,mul_T_assoc,Int.natCast_add]⟩

theorem decompose : DecompositionMonoid A := by
  constructor
  intro x a b h
  obtain ⟨y,h⟩:=h
  obtain ⟨u,hu⟩:=clear_den x
  obtain ⟨v,hv⟩:=clear_den y
  obtain ⟨r,hr⟩:=clear_den a
  obtain ⟨s,hs⟩:=clear_den b
  let m := u+v+r+s
  obtain ⟨p,hp⟩:=hu m (by unfold m; omega)
  obtain ⟨q,hq⟩:=hv m (by unfold m; omega)
  obtain ⟨c,hc⟩:=hr m (by unfold m; omega)
  obtain ⟨d,hd⟩:=hs m (by unfold m; omega)
  have eq : c*d=p*q := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,map_mul,hc,hd,hp,hq,mul_mul_mul_comm a,mul_mul_mul_comm x,h]
  obtain ⟨j,k,hj,hk,hjk⟩ := exists_dvd_and_dvd_of_dvd_mul (show p∣c*d from ⟨q,eq⟩)
  have ja : toLaurent j ∣ a := by
    have z:=map_dvd toLaurent hj
    rw [hc,(isUnit_T _).dvd_mul_right] at z
    exact z
  have kb : toLaurent k ∣ b := by
    have z:=map_dvd toLaurent hk
    rw [hd,(isUnit_T _).dvd_mul_right] at z
    exact z
  refine ⟨toLaurent j, toLaurent k * T (-(m:ℤ)), ja, ?_, ?_⟩
  · obtain ⟨v,hv⟩:=kb
    refine ⟨v*T m,?_⟩
    rw [mul_mul_mul_comm,←T_add,neg_add_cancel,T_zero,mul_one,hv]
  · rw [←mul_assoc,←map_mul,←hjk,hp,mul_T_assoc,add_neg_cancel,T_zero,mul_one]

#print axioms decompose
end
end GolaySkew
