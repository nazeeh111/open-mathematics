import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import OddFold

open Polynomial Finset
namespace FoldAffine
abbrev F := ZMod 2
abbrev P := Polynomial F

def bit : Bool → F | true => 1 | false => 0

theorem bitXor (a b : Bool) : bit (a ^^ b)=bit a+bit b := by
  cases a <;> cases b <;> decide

private theorem bitAnd (a b : Bool) : bit (a && b)=bit a*bit b := by
  cases a <;> cases b <;> decide

noncomputable def row (n : Nat) (f : Nat → F) : P :=
  ∑ i ∈ range n, monomial i (f i)

theorem coeffRow (n : Nat) (f : Nat → F) (k : Nat) :
    (row n f).coeff k=if k<n then f k else 0 := by
  simp [row,finset_sum_coeff,coeff_monomial]

noncomputable def bits (n : Nat) (a : Nat → Bool) : P := row n (bit ∘ a)

private theorem evalBits (n : Nat) (a : Nat → Bool) :
    (bits n a).eval 1=bit (OddFold.intervalParity a 0 n) := by
  induction n with
  | zero => simp [bits,row,OddFold.intervalParity,bit]
  | succ n ih =>
    simp only [bits,row,sum_range_succ,eval_add,eval_monomial,one_pow,mul_one]
    simp only [bits,row] at ih
    rw [ih,OddFold.intervalParity,bitXor]
    simp

noncomputable def cap (width : Nat) (a b : P) : P :=
  row width (fun i => a.coeff i*b.coeff i)

private theorem capAdd (n : Nat) (a b c : P) :
    cap n (a+b) c=cap n a c+cap n b c := by
  ext k
  simp only [cap,coeffRow,coeff_add]
  split <;> simp [add_mul]

private theorem capAddR (n : Nat) (a b c : P) :
    cap n a (b+c)=cap n a b+cap n a c := by
  ext k
  simp only [cap,coeffRow,coeff_add]
  split <;> simp [mul_add]

private theorem capBits (n : Nat) (a b : Nat → Bool) :
    cap n (bits n a) (bits n b)=bits n (OddFold.intersect a b) := by
  ext k
  simp only [cap,bits,coeffRow,Function.comp_apply,OddFold.intersect,bitAnd]
  split <;> simp_all

private theorem evalPal (m : Nat) (a b : Nat → Bool)
    (ha : OddFold.palindrome m a) (hb : OddFold.palindrome m b) :
    (cap (2*m+1) (bits (2*m+1) a) (bits (2*m+1) b)).eval 1 =
      (bits (2*m+1) a).eval 1 * (bits (2*m+1) b).eval 1 := by
  rw [capBits,evalBits,evalBits,evalBits,←bitAnd]
  have eq (w : Nat → Bool) := OddFold.parity_eq_interval m w m (by omega)
  simp only [Nat.sub_self] at eq
  rw [←eq,←eq,←eq,OddFold.product_parity_eq_intersection m a b ha hb]

noncomputable def K (p : Nat) : P := 1 + X^p

private theorem coeffK (p : Nat) (a : P) (k : Nat) :
    (K p*a).coeff k=a.coeff k+(if p≤k then a.coeff (k-p) else 0) := by
  simp [K,add_mul,coeff_X_pow_mul']

private theorem repeatCap (p : Nat) (a b : Nat → Bool) :
    cap (2*p) (K p*bits p a) (K p*bits p b)=K p*cap p (bits p a) (bits p b) := by
  ext k
  simp only [cap,coeffRow,coeffK,bits,Function.comp_apply]
  by_cases h : k<p
  · have h' : k<2*p := by omega
    simp [h,h',show ¬p≤k by omega]
  · by_cases h' : k<2*p
    · simp [h,h',show p≤k by omega,show k-p<p by omega]
    · simp [h,h',show p≤k by omega,show ¬k-p<p by omega]

noncomputable def H (m : Nat) : P := bits (2*m+1) (fun _ => true)

private theorem evalH (m : Nat) : (H m).eval 1=1 := by
  rw [H,evalBits]
  have he := OddFold.parity_eq_interval m (fun _ => true) m (by omega)
  have hp := OddFold.parity_center m (fun _ => true) (by intro _ _; rfl) m (by omega)
  simp only [Nat.sub_self] at he
  rw [←he,hp]
  rfl

theorem uniformK (m : Nat) : (X-C (1:F))*H m=K (2*m+1) := by
  ext j
  rw [sub_mul,coeff_sub,C_1,one_mul]
  simp only [H,bits,coeffRow,Function.comp_apply,K,coeff_add,coeff_one,coeff_X_pow]
  rw [←pow_one (X:P),coeff_X_pow_mul']
  simp only [bits,coeffRow,Function.comp_apply,bit]
  by_cases z : j=0
  · subst j; simp
  by_cases e : j=2*m+1
  · subst j; simp [show ¬2*m+1=0 by omega,show 1≤2*m+1 by omega]
  by_cases l : j<2*m+1
  · simp [z,e,Ne.symm z,Ne.symm e,l,show 1≤j by omega,show j-1<2*m+1 by omega]
  · simp [z,e,Ne.symm z,Ne.symm e,l,show 1≤j by omega,show ¬j-1<2*m+1 by omega]

/-- The cubic second difference vanishes for arbitrary odd half-width,
palindromic variations, and any shared inverse multiplier modulo H. -/
theorem bracket (m : Nat) (a b c d : Nat → Bool)
    (ha : OddFold.palindrome m a) (hb : OddFold.palindrome m b)
    (hc : OddFold.palindrome m c) (hd : OddFold.palindrome m d)
    (M : P)
    (bmod : H m ∣ bits (2*m+1) b - M*bits (2*m+1) a)
    (dmod : H m ∣ bits (2*m+1) d - M*bits (2*m+1) c) :
    let n := 2*m+1
    let A := bits n a
    let B := bits n b
    let C' := bits n c
    let D := bits n d
    K n ∣ (A*D+C'*B+H m*(cap n A D+cap n C' B)) := by
  dsimp only
  let n := 2*m+1
  let A := bits n a
  let B := bits n b
  let C' := bits n c
  let D := bits n d
  let Q := A*D+C'*B+H m*(cap n A D+cap n C' B)
  change K n ∣ Q
  obtain ⟨u,hu⟩ := bmod
  obtain ⟨v,hv⟩ := dmod
  change B-M*A=H m*u at hu
  change D-M*C'=H m*v at hv
  let E := A*v-C'*u+(cap n A D+cap n C' B)
  have div : Q=H m*E := by
    have re : A*D-C'*B = H m*(A*v-C'*u) := by
      rw [sub_eq_iff_eq_add.mp hu,sub_eq_iff_eq_add.mp hv]
      ring
    have neg : A*D+C'*B=A*D-C'*B := by simp [sub_eq_add_neg,CharTwo.neg_eq]
    dsimp only [Q,E]
    rw [neg,re]
    ring
  have ev : Q.eval 1=0 := by
    simp only [Q,eval_add,eval_mul,evalH,A,B,C',D,n,evalPal m a d ha hd,
      evalPal m c b hc hb,one_mul,CharTwo.add_self_eq_zero]
  rw [div,eval_mul,evalH,one_mul] at ev
  obtain ⟨g,hg⟩ := (Polynomial.dvd_iff_isRoot.mpr ev)
  refine ⟨g,?_⟩
  rw [div,hg,show K n=(X-C (1:F))*H m from (uniformK m).symm]
  ring

noncomputable def defect (p : Nat) (j h s t : P) : P :=
  s*t+j*cap (2*p) s t+h

theorem affineSecond (m : Nat) (s t h M : P) (a b c d : Nat → Bool)
    (ha : OddFold.palindrome m a) (hb : OddFold.palindrome m b)
    (hc : OddFold.palindrome m c) (hd : OddFold.palindrome m d)
    (bmod : H m ∣ bits (2*m+1) b - M*bits (2*m+1) a)
    (dmod : H m ∣ bits (2*m+1) d - M*bits (2*m+1) c) :
    let p := 2*m+1
    let k := K p
    let j := k*H m
    let A := k*bits p a
    let B := k*bits p b
    let C' := k*bits p c
    let D := k*bits p d
    k^3 ∣ defect p j h (s+A+C') (t+B+D) - defect p j h (s+A) (t+B)
      - defect p j h (s+C') (t+D) + defect p j h s t := by
  dsimp only
  obtain ⟨u,hu⟩ := bracket m a b c d ha hb hc hd M bmod dmod
  refine ⟨u,?_⟩
  simp only [defect,capAdd,capAddR,repeatCap]
  calc
    _ = (K (2*m+1))^2 *
        ((bits (2*m+1) a)*(bits (2*m+1) d)+(bits (2*m+1) c)*(bits (2*m+1) b)+
         H m*(cap (2*m+1) (bits (2*m+1) a) (bits (2*m+1) d)+
               cap (2*m+1) (bits (2*m+1) c) (bits (2*m+1) b))) := by ring
    _ = _ := by rw [hu]; ring

#print axioms affineSecond
end FoldAffine
