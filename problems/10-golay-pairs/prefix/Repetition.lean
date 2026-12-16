import FactorialBound

/-! Repeat a finite binary word to reach any prescribed prefix length. -/
namespace PrefixBound
open Polynomial
set_option maxHeartbeats 1800000
set_option Elab.async false
noncomputable section
variable {p l d : ℕ} {A B : ℤ[X]}

def repeats (l : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | j+1 => 1+X^l * repeats l j

lemma first_repeat (hl : 0<l) (first : A.coeff 0=1) (j : ℕ) :
    (repeats l j * A).coeff 0=1 := by
  cases j with
  | zero => simpa [repeats] using first
  | succ j =>
    rw [repeats,add_mul,one_mul,mul_assoc,coeff_add,first,coeff_X_pow_mul',
      if_neg (by omega),add_zero]

lemma repeat_signs (hl : 0<l) (sa : Signs l A)
    (zero : ∀ i, l ≤ i → A.coeff i=0) (j : ℕ) :
    Signs j (repeats l j * A) := by
  induction j with
  | zero =>
    intro i hi
    omega
  | succ j ih =>
    intro i hi
    rw [repeats,add_mul,one_mul,mul_assoc]
    simp only [coeff_add,coeff_X_pow_mul']
    by_cases h : l ≤ i
    · rw [if_pos h, zero i h, zero_add]
      exact ih (i-l) (by omega)
    · rw [if_neg h,add_zero]
      exact sa i (by omega)

theorem all_prefixes [NeZero p] (hp : Odd p)
    {W : (ZMod p)[X]} {a : ZMod p} (hl : 0<l)
    (sa : Signs l A) (sb : Signs l B)
    (za : ∀ i, l ≤ i → A.coeff i=0) (zb : ∀ i, l ≤ i → B.coeff i=0)
    (first : A.coeff 0=1) (w0 : W.coeff 0=1) (size : W.natDegree ≤ d)
    (ha : a*a= -1) (eq : reduceTo p A*reflect d W=C a*(reduceTo p B*W))
    (j : ℕ) : p^(j-d) ≤ j.factorial := by
  refine factorial_bound (a:=-a) hp (repeat_signs hl sa za j) (repeat_signs hl sb zb j)
    (first_repeat hl first j) w0 size (by rw [neg_mul_neg,ha]) ?_
  have distribute (D : ℤ[X]) :
      reduceTo p (repeats l j * D)=reduceTo p (repeats l j) * reduceTo p D := by
    simp only [reduceTo,Polynomial.map_mul]
  have unit : (C (-a) : (ZMod p)[X]) * C a = 1 := by
    rw [←map_mul,neg_mul,ha,neg_neg,map_one]
  rw [distribute,distribute,mul_assoc,mul_assoc,eq,
      mul_left_comm (C (-a)) (reduceTo p (repeats l j)),←mul_assoc (C (-a)),unit,one_mul]

#print axioms all_prefixes
end
end PrefixBound
