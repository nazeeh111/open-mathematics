import FoldAffine
import FoldInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace FoldCombined
open Polynomial FoldAffine

/-- All cubic interpolation hypotheses follow from the starting inverse
congruence and the two varied inverse congruences. All three are modulo J. -/
theorem cubic_from_inverses (m : Nat) (s t : P) (a b c d : Nat → Bool)
    (ha : OddFold.palindrome m a) (hb : OddFold.palindrome m b)
    (hc : OddFold.palindrome m c) (hd : OddFold.palindrome m d)
    (base : K (2*m+1)*H m ∣ s*t - X^(2*(2*m+1)-1))
    (left : K (2*m+1)*H m ∣
      (s+K (2*m+1)*bits (2*m+1) a)*(t+K (2*m+1)*bits (2*m+1) b) - X^(2*(2*m+1)-1))
    (right : K (2*m+1)*H m ∣
      (s+K (2*m+1)*bits (2*m+1) c)*(t+K (2*m+1)*bits (2*m+1) d) - X^(2*(2*m+1)-1)) :
    let p := 2*m+1
    let k := K p
    let j := k*H m
    let h := X^(2*p-1)
    let A := k*bits p a
    let B := k*bits p b
    let C' := k*bits p c
    let D := k*bits p d
    k^3 ∣ defect p j h (s+A+C') (t+B+D) - defect p j h (s+A) (t+B)
      - defect p j h (s+C') (t+D) + defect p j h s t := by
  let p := 2*m+1
  let n := K p
  have hp : 0<p := by dsimp [p]; omega
  have kn : n≠0 := by
    intro hz
    have eq := congrArg (fun q : P => q.eval 0) hz
    simp [n,K,zero_pow (by omega : p≠0)] at eq
  have hk : H m ∣ n := by
    refine ⟨X-C (1:F),?_⟩
    exact (uniformK m).symm.trans (mul_comm _ _)
  have hx : H m ∣ X*X^(2*p-1)-(1:P) := by
    rw [FoldInverse.monomial_unit X p hp]
    exact dvd_pow hk (by decide : 2≠0)
  have hleft := FoldInverse.shared_multiplier n (H m) s t (X^(2*p-1)) X
    (bits p a) (bits p b) kn hk hx base left
  have hright := FoldInverse.shared_multiplier n (H m) s t (X^(2*p-1)) X
    (bits p c) (bits p d) kn hk hx base right
  exact affineSecond m s t (X^(2*p-1)) (X*t*t) a b c d ha hb hc hd hleft hright

/-- Normalized inverses are unique in the degree window. -/
theorem normalized_unique (J s t u h x : P) (hn : J≠0) (hc : J.coeff 0=1)
    (ht : J ∣ s*t-h) (hu : J ∣ s*u-h) (hx : J ∣ x*h-1)
    (hd : (t-u).natDegree ≤ J.natDegree) (h0 : t.coeff 0=u.coeff 0) : t=u := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hu
  obtain ⟨c,hc'⟩ := hx
  let q := x*u*(a-b)-(x*b+c)*(t-u)
  have hdiv : t-u = J*q := by
    have h1 : s*(t-u)=J*(a-b) := by
      calc
        _ = (s*t-h)-(s*u-h) := by ring
        _ = _ := by rw [ha,hb]; ring
    have h2 : x*s*u-1=J*(x*b+c) := by
      calc
        _ = x*(s*u-h)+(x*h-1) := by ring
        _ = _ := by rw [hb,hc']; ring
    calc
      _ = x*u*(s*(t-u))-(x*s*u-1)*(t-u) := by ring
      _ = _ := by rw [h1,h2]; dsimp [q]; ring
  by_contra ne
  have qne : q≠0 := by
    intro z
    have hz : t-u=0 := by simpa [z] using hdiv
    exact ne (sub_eq_zero.mp hz)
  have ndeg := Polynomial.natDegree_mul hn qne
  rw [hdiv,ndeg] at hd
  have degree0 : q.natDegree=0 := by omega
  have const := congrArg (fun z : P => z.coeff 0) hdiv
  simp [coeff_sub,mul_coeff_zero,h0,hc] at const
  have eq := Polynomial.eq_C_of_natDegree_eq_zero degree0
  rw [←const] at eq
  exact qne (by simpa using eq)

#print axioms cubic_from_inverses
#print axioms normalized_unique
end FoldCombined
