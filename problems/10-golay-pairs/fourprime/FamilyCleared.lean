import Mathlib.Tactic.Ring
import Mathlib.Algebra.GeomSum

/-! Cleared two-variable polynomial identity for the length 16q+4
signs. Put x=z^(4q) and s=(-1)^q. The numerator of A is 1-s*x,
with denominator 1+z^4. Reversals below are scaled by z^10*x^4. -/
namespace FourPrimeCleared
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {K : Type*} [CommRing K]

def numE (z x a c : K) : K :=
  z*(x*(c-a)+x^3*z^4*a)+z^2*(x+x^3*z^4)*a

def numF (z x s a c : K) : K :=
  (1-z^4*x^2)*a+s*x*c+z*(-s*x+x^2)*c+z^3*(1-x^2)*a

def revE (z x b c : K) : K :=
  z^5*x^3*c-z^9*x^2*b+z^5*b+z^8*x^2*b+z^4*b

def revF (z x s b c : K) : K :=
  z^10*x^3*b-z^6*x*b+s*z^6*x^3*c-s*z^5*x^3*c+
  z^5*x^2*c+z^7*x^3*b-z^7*x*b

theorem identity (z x s : K) (hs : s=1 ∨ s= -1) :
    let a := 1-s*x
    let b := x-s
    let c := 1+z^4
    numE z x a c * revE z x b c + numF z x s a c * revF z x s b c =
      2*z^6*x^4*c^2 + 8*z^10*x^3*a*b := by
  dsimp only [numE,numF,revE,revF]
  rcases hs with rfl|rfl <;> ring

#print axioms identity

theorem numerator (z : K) (q : ℕ) :
    (∑ i ∈ Finset.range q, (-z^4)^i)*(1+z^4) = 1-(-1:K)^q*(z^4)^q := by
  have h := geom_sum_mul_neg (-z^4) q
  rw [sub_neg_eq_add] at h
  rw [h,←mul_pow,neg_one_mul]

#print axioms numerator
end FourPrimeCleared
