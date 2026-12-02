import FoldAffine
import FoldInverse

namespace FoldCyclic
open Polynomial FoldAffine

/-- Actual XOR of the two p-bit halves, lifted as a polynomial over F₂. -/
noncomputable def fold (p : Nat) (s : Nat → Bool) : P :=
  bits p (fun i => s i ^^ s (p+i))

theorem xor_halves (p : Nat) (s : Nat → Bool) :
    bits (2*p) s = fold p s+K p*bits p (fun i => s (p+i)) := by
  ext k
  by_cases lo : k<p
  · have h : k<2*p := by omega
    simp [fold,K,add_mul,bits,coeffRow,coeff_X_pow_mul',lo,h,show ¬p≤k by omega,
      bitXor,add_assoc,CharTwo.add_self_eq_zero]
  · by_cases hi : k<2*p
    · simp [fold,K,add_mul,bits,coeffRow,coeff_X_pow_mul',lo,hi,show p≤k by omega,
        show k-p<p by omega,show p+(k-p)=k by omega]
    · simp [fold,K,add_mul,bits,coeffRow,coeff_X_pow_mul',lo,hi,show p≤k by omega,
        show ¬k-p<p by omega]

/-- The ordinary modular-inverse congruence gives the cyclic inverse product
of the actual two folds, including their monomial normalization. -/
theorem folded_inverse (m : Nat) (s t : Nat → Bool) :
    let p := 2*m+1
    let S := bits (2*p) s
    let T := bits (2*p) t
    K p*H m ∣ S*T-X^(2*p-1) →
      K p ∣ fold p s*fold p t-X^(p-1) := by
  intro p S T h
  have hp : 0<p := by dsimp [p]; omega
  obtain ⟨w,hw⟩ := h
  let b := bits p (fun i => s (p+i))
  let d := bits p (fun i => t (p+i))
  let D := fold p s
  let E := fold p t
  have hS : S=D+K p*b := xor_halves p s
  have hT : T=E+K p*d := xor_halves p t
  have hpow : (X:P)^(2*p-1)-X^(p-1)=K p*X^(p-1) := by
    rw [show 2*p-1=p+(p-1) by omega,pow_add]
    simp [K,add_mul,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  refine ⟨H m*w-b*E-D*d-K p*b*d+X^(p-1),?_⟩
  change D*E-X^(p-1)=_
  calc
    _ = (S*T-X^(2*p-1))+(X^(2*p-1)-X^(p-1))-K p*(b*E+D*d+K p*b*d) := by rw [hS,hT];ring
    _ = _ := by rw [hw,hpow];ring

theorem centered_inverse (m : Nat) (s t : Nat → Bool) :
    let p := 2*m+1
    let k := K p
    let x := (X:P)^(m+1)
    k*H m ∣ bits (2*p) s*bits (2*p) t-X^(2*p-1) →
      k ∣ (x*fold p s)*(x*fold p t)-1 := by
  intro p k x h
  obtain ⟨w,hw⟩ := folded_inverse m s t h
  change fold p s * fold p t-X^(p-1)=k*w at hw
  have exp : x*x*X^(p-1)=(X:P)^(2*p) := by
    dsimp only [x]
    rw [←pow_add,←pow_add]
    congr 1
    dsimp only [p]
    omega
  have hpow : (X:P)^(2*p)-1=k^2 := by
    change (X:P)^(2*p)-1=(1+X^p)^2
    rw [←FoldInverse.monomial_unit X p (by dsimp [p];omega),←pow_succ',
      show 2*p-1+1=2*p by dsimp [p];omega]
  refine ⟨x*x*w+k,?_⟩
  calc
    _ = x*x*(fold p s*fold p t-X^(p-1))+(x*x*X^(p-1)-1) := by ring
    _ = _ := by rw [hw,exp,hpow];ring

#print axioms centered_inverse
end FoldCyclic
