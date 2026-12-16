import FamilyCleared

/-! Evaluation of the cleared identity at z and its inverse. -/
namespace FourPrime
open FourPrimeCleared
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {K : Type*} [Field K]

def first (z x a : K) : K :=
  z*(x*(1-a)+x^3*z^4*a)+z^2*(x+x^3*z^4)*a

def second (z x s a : K) : K :=
  (1-z^4*x^2)*a+s*x+z*(-s*x+x^2)+z^3*(1-x^2)*a

private theorem scaledE (z x a c : K) :
    c*first z x a = numE z x (a*c) c := by
  unfold numE first
  ring

private theorem scaledF (z x s a c : K) :
    c*second z x s a = numF z x s (a*c) c := by
  unfold numF second
  ring

private theorem backE (z x s : K) (hz : z≠0) (hx : x≠0) :
    z^10*x^4*numE z⁻¹ x⁻¹ (1-s*x⁻¹) (1+(z⁻¹)^4) =
       revE z x (x-s) (1+z^4) := by
  calc
    _ =
        z^5*x^3*(z*z⁻¹)^5*(x*x⁻¹)^1 +
        s*z^9*x^2*(z*z⁻¹)^1*(x*x⁻¹)^2 +
        z^5*x^1*(z*z⁻¹)^5*(x*x⁻¹)^3 +
        (-s)*z^5*x^0*(z*z⁻¹)^5*(x*x⁻¹)^4 +
        z^8*x^3*(z*z⁻¹)^2*(x*x⁻¹)^1 +
        (-s)*z^8*x^2*(z*z⁻¹)^2*(x*x⁻¹)^2 +
        z^4*x^1*(z*z⁻¹)^6*(x*x⁻¹)^3 +
        (-s)*z^4*x^0*(z*z⁻¹)^6*(x*x⁻¹)^4 := by
      unfold numE
      ring
    _ = _ := by
      simp only [mul_inv_cancel₀ hz,mul_inv_cancel₀ hx,one_pow,mul_one]
      unfold revE
      ring

private theorem backF (z x s : K) (hz : z≠0) (hx : x≠0) :
    z^10*x^4*numF z⁻¹ x⁻¹ s (1-s*x⁻¹) (1+(z⁻¹)^4) =
       revF z x s (x-s) (1+z^4) := by
  calc
    _ =
        z^10*x^4*(z*z⁻¹)^0*(x*x⁻¹)^0 +
        (-1)*z^6*x^2*(z*z⁻¹)^4*(x*x⁻¹)^2 +
        s*z^6*x^1*(z*z⁻¹)^4*(x*x⁻¹)^3 +
        s*z^6*x^3*(z*z⁻¹)^4*(x*x⁻¹)^1 +
        (-s)*z^9*x^3*(z*z⁻¹)^1*(x*x⁻¹)^1 +
        (-s)*z^5*x^3*(z*z⁻¹)^5*(x*x⁻¹)^1 +
        z^9*x^2*(z*z⁻¹)^1*(x*x⁻¹)^2 +
        z^5*x^2*(z*z⁻¹)^5*(x*x⁻¹)^2 +
        z^7*x^4*(z*z⁻¹)^3*(x*x⁻¹)^0 +
        (-s)*z^7*x^3*(z*z⁻¹)^3*(x*x⁻¹)^1 +
        (-1)*z^7*x^2*(z*z⁻¹)^3*(x*x⁻¹)^2 +
        s*z^7*x^1*(z*z⁻¹)^3*(x*x⁻¹)^3 := by
      unfold numF
      ring
    _ = _ := by
      simp only [mul_inv_cancel₀ hz,mul_inv_cancel₀ hx,one_pow,mul_one]
      unfold revF
      ring

private theorem norm (z x a b s : K) (hz : z≠0) (hx : x≠0)
    (hc : 1+z^4≠0) (hs : s=1 ∨ s= -1)
    (ha : a*(1+z^4)=1-s*x) (hb : b*(1+(z⁻¹)^4)=1-s*x⁻¹) :
    first z x a * first z⁻¹ x⁻¹ b +
        second z x s a * second z⁻¹ x⁻¹ s b = 2+8*a*b := by
  have e : z^4*(1+(z⁻¹)^4) = 1+z^4 := by
    rw [mul_add,mul_one,←mul_pow,mul_inv_cancel₀ hz,one_pow,add_comm]
  have hv : 1+(z⁻¹)^4 ≠ 0 := by
    intro h
    rw [h,mul_zero] at e
    exact hc e.symm
  have j : x*(1-s*x⁻¹)=x-s := by
    rw [mul_sub,mul_one,mul_left_comm x s,mul_inv_cancel₀ hx,mul_one]
  let c := 1+z^4
  let d := 1+(z⁻¹)^4
  let m := z^10*x^4
  have nn : m≠0 := mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hx)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc hv) nn)
  calc
    _ = (c*first z x a) * (m*(d*first z⁻¹ x⁻¹ b)) +
        (c*second z x s a) * (m*(d*second z⁻¹ x⁻¹ s b)) := by
      dsimp [c,d]
      ring
    _ = 2*z^6*x^4*c^2 + 8*z^10*x^3*(1-s*x)*(x-s) := by
      dsimp [m,c,d]
      rw [scaledE,scaledE,scaledF,scaledF,ha,hb,backE _ _ _ hz hx,backF _ _ _ hz hx]
      exact identity z x s hs
    _ = 2*z^6*x^4*c*(z^4*d) + 8*z^10*x^3*(a*c)*(x*(b*d)) := by
      rw [show z^4*d=c from e,show a*c=1-s*x from ha,
          show b*d=1-s*x⁻¹ from hb,j]
      ring
    _ = _ := by
      dsimp [m,c,d]
      ring

def alt (q : ℕ) (z : K) := ∑ i ∈ Finset.range q, (-z^4)^i

private theorem sign (q : ℕ) : (-1 : K)^q=1 ∨ (-1 : K)^q= -1 := by
  induction q with
  | zero => simp
  | succ q h =>
    rw [pow_succ]
    rcases h with h|h <;> simp [h]

theorem family (q : ℕ) (z : K) (hz : z≠0) (hc : 1+z^4≠0) :
    let x := (z^4)^q
    let s := (-1:K)^q
    let a := alt q z
    let b := alt q (z⁻¹)
    first z x a * first z⁻¹ x⁻¹ b +
        second z x s a * second z⁻¹ x⁻¹ s b = 2+8*a*b := by
  dsimp only
  apply norm _ _ _ _ _ hz (pow_ne_zero q (pow_ne_zero 4 hz)) hc (sign q)
  · exact numerator z q
  · rw [←inv_pow,←inv_pow]
    exact numerator (z⁻¹) q

#print axioms family
end FourPrime
