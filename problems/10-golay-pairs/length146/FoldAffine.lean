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

private theorem bitXor (a b : Bool) : bit (a ^^ b)=bit a+bit b := by
  cases a <;> cases b <;> decide

private theorem bitAnd (a b : Bool) : bit (a && b)=bit a*bit b := by
  cases a <;> cases b <;> decide

noncomputable def row (n : Nat) (f : Nat → F) : P :=
  ∑ i ∈ range n, monomial i (f i)

private theorem coeffRow (n : Nat) (f : Nat → F) (k : Nat) :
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

end FoldAffine
