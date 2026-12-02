import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

namespace FoldInverse

section Ring
variable {R : Type*} [CommRing R]

/-- Shifts by k vanish to second order modulo kH when H divides k. Thus
the valid modular-inverse changes are closed under addition. -/
theorem add_variation (k H s t h a b c d : R) (hk : H ∣ k)
    (base : k*H ∣ s*t-h)
    (left : k*H ∣ (s+k*a)*(t+k*b)-h)
    (right : k*H ∣ (s+k*c)*(t+k*d)-h) :
    k*H ∣ (s+k*(a+c))*(t+k*(b+d))-h := by
  obtain ⟨r,hr⟩ := hk
  obtain ⟨u,hu⟩ := base
  obtain ⟨v,hv⟩ := left
  obtain ⟨w,hw⟩ := right
  refine ⟨v+w-u+r*(a*d+c*b),?_⟩
  calc
    _ = ((s+k*a)*(t+k*b)-h)+((s+k*c)*(t+k*d)-h)-(s*t-h)+k*k*(a*d+c*b) := by ring
    _ = _ := by rw [hv,hw,hu,hr]; ring

/-- Every variation uses the same multiplier x t² modulo H whenever
x h ≡ 1 mod H. This gives the multiplier hypotheses of FoldAffine.bracket
directly from the original two inverse congruences. -/
theorem shared_multiplier [IsDomain R] [CharP R 2] (k H s t h x a b : R)
    (kn : k ≠ 0) (hk : H ∣ k) (hx : H ∣ x*h-1)
    (base : k*H ∣ s*t-h) (change : k*H ∣ (s+k*a)*(t+k*b)-h) :
    H ∣ b-(x*t*t)*a := by
  obtain ⟨r,hr⟩ := hk
  obtain ⟨w,hw⟩ := hx
  obtain ⟨u,hu⟩ := base
  obtain ⟨v,hv⟩ := change
  have step : k*(s*b+t*a+k*a*b)=k*(H*(v-u)) := by
    calc
      _ = ((s+k*a)*(t+k*b)-h)-(s*t-h) := by ring
      _ = _ := by rw [hv,hu]; ring
  have loss := mul_left_cancel₀ kn step
  have d : s*b-t*a = H*(v-u-r*a*b) := by
    calc
      _ = s*b+t*a := by simp [sub_eq_add_neg,CharTwo.neg_eq]
      _ = H*(v-u)-k*a*b := by rw [←loss]; ring
      _ = _ := by rw [hr]; ring
  have inv : x*s*t-1=H*(x*k*u+w) := by
    calc
      _ = x*(s*t-h)+(x*h-1) := by ring
      _ = _ := by rw [hu,hw]; ring
  refine ⟨x*t*(v-u-r*a*b)-(x*k*u+w)*b,?_⟩
  calc
    _ = x*t*(s*b-t*a)-(x*s*t-1)*b := by ring
    _ = _ := by rw [d,inv]; ring

/-- At the ordinary correction monomial h=x^(2p-1), x h-1=k² for
k=1+x^p. This yields the inverse in shared_multiplier. -/
theorem monomial_unit [CharP R 2] (x : R) (p : Nat) (hp : 0<p) :
    x*x^(2*p-1)-1=(1+x^p)^2 := by
  rw [←pow_succ',show 2*p-1+1=2*p by omega,show 2*p=p*2 by omega,pow_mul]
  simp [CharTwo.add_sq,sub_eq_add_neg,CharTwo.neg_eq,add_comm]

end Ring

#print axioms shared_multiplier
end FoldInverse
