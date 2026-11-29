import Std

namespace GolaySupport

/-- The coefficient of x^j in the length-m all-ones polynomial over F₂. -/
def ones (m j : Nat) : Bool := decide (j < m)

/-- Coefficients of P(x²), i.e. the Frobenius square over F₂. -/
def square (p : Nat → Bool) (j : Nat) : Bool :=
  if j % 2 = 0 then p (j / 2) else false

/-- Coefficients of (1+x)P(x) in F₂[x]. -/
def timesOnePlusX (p : Nat → Bool) (j : Nat) : Bool :=
  p j ^^ (if j = 0 then false else p (j-1))

theorem double_ones (m j : Nat) :
    ones (2*m) j = timesOnePlusX (square (ones m)) j := by
  unfold ones timesOnePlusX square
  repeat' split
  all_goals simp_all <;> omega

/-- Modulo x^m+1 the residue at i is the XOR of the two copies. If the
residue equals J_m, then every position is chosen exactly once across copies. -/
theorem folded_all_ones (m : Nat) (s : Nat → Bool)
    (h : ∀ i < m, (s i ^^ s (i+m)) = true) (i : Nat) (hi : i < m) :
    s (i+m) = !(s i) := by
  have hbit := h i hi
  cases h1 : s i <;> cases h2 : s (i+m) <;> simp_all

theorem order_two_mod_53 :
    2^52 % 53 = 1 ∧ ∀ k : Fin 52, k.val ≠ 0 → 2^k.val % 53 ≠ 1 := by decide

#print axioms double_ones
#print axioms folded_all_ones
#print axioms order_two_mod_53

end GolaySupport
