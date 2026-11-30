import SelectorIdentity

namespace GolayResidueThree
open GolaySelector

private theorem conv_right (f g : Coefficients) (n : Nat) :
    mul f g (n+1) = ((f (n+1) && g 0) ^^ mul f (tail g) n) := by
  induction n generalizing f with
  | zero => simp [mul,tail,Bool.xor_comm]
  | succ n ih =>
    rw [mul,ih (tail f),mul]
    change ((f 0 && g (n+2)) ^^ ((f (n+2) && g 0) ^^ mul (tail f) (tail g) n)) = _
    simp only [← Bool.xor_assoc]
    rw [Bool.xor_comm (f 0 && g (n+2))]
    rfl

private theorem square_drop (f : Coefficients) (n : Nat) :
    mul f f (n+2) = mul (tail f) (tail f) n := by
  rw [mul,conv_right (tail f) f n]
  change ((f 0 && f (n+2)) ^^ ((f (n+2) && f 0) ^^ _)) = _
  rw [Bool.and_comm (f (n+2)),←Bool.xor_assoc]
  simp

theorem square_even (f : Coefficients) (k : Nat) : mul f f (2*k) = f k := by
  induction k generalizing f with
  | zero => simp [mul]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, square_drop,ih]
    rfl

theorem square_odd (f : Coefficients) (k : Nat) : mul f f (2*k+1) = false := by
  induction k generalizing f with
  | zero =>
    simp [mul,tail,Bool.and_comm]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, square_drop,ih]

/-- For inputs supported in width N, these are the coefficients of the square
reduced modulo 1+z^N. Its ordinary degree is at most 2N-2. -/
def foldedSquare (N : Nat) (f : Coefficients) (i : Nat) : Bool :=
  mul f f i ^^ mul f f (i+N)

theorem folded_odd (m : Nat) (f : Coefficients) (k : Nat) :
    foldedSquare (2*m) f (2*k+1) = false := by
  simp [foldedSquare,show 2*k+1+2*m = 2*(k+m)+1 by omega,square_odd]

theorem folded_even (m : Nat) (f : Coefficients) (k : Nat) :
    foldedSquare (2*m) f (2*k) = (f k ^^ f (k+m)) := by
  simp [foldedSquare,show 2*k+2*m = 2*(k+m) by omega,square_even]

/-- A square cannot be the last monomial modulo J_(2m) for m>1:
the two possible representatives modulo 1+z^(2m) differ by J_(2m). -/
theorem no_last_monomial (m : Nat) (hm : 1<m) (f : Coefficients) (c : Bool) :
    ¬ (∀ i, i < 2*m → foldedSquare (2*m) f i = (c ^^ decide (i=2*m-1))) := by
  intro h
  have h₁ := h 1 (by omega)
  have h₂ := h (2*(m-1)+1) (by omega)
  have ne : 1 ≠ 2*m-1 := by omega
  have eq : 2*(m-1)+1 = 2*m-1 := by omega
  rw [show 1 = 2*0+1 by decide, folded_odd] at h₁
  rw [folded_odd] at h₂
  have left : false = c := by simpa only [ne,decide_false,Bool.xor_false] using h₁
  have right : false = (c ^^ true) := by simpa only [eq,decide_true] using h₂
  cases c <;> contradiction

/-- A zero cyclic square repeats its first half. -/
theorem zero_forces_repeat (m : Nat) (f : Coefficients)
    (h : ∀ i, i < 2*m → foldedSquare (2*m) f i = false) :
    ∀ k, k < m → f k = f (k+m) := by
  intro k hk
  have h₁ := h (2*k) (by omega)
  rw [folded_even] at h₁
  cases a : f k <;> cases b : f (k+m) <;> simp_all

#print axioms no_last_monomial
#print axioms zero_forces_repeat
end GolayResidueThree
