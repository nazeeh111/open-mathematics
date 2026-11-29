import ConstantDerivative

open Golomb.Moments Golomb.Conjugacy

example (n : Nat) (f : Cube n → Bool)
    (constant : ∀ u, UnitDirection n u → ∃ b, ∀ x,
      Bool.xor (f (add n x u)) (f x) = b)
    (atZero : f (zero n) = false) :
    ∃ mask : Cube n, ∀ x, f x = applyMask n mask x :=
  maskOfCoordinateDerivatives n f constant atZero

example (n : Nat) (f : Cube n → Bool) (shift : Cube n → Cube n) (u : Cube n)
    (onto : ∀ x, ∃ y, shift y = x)
    (preserve : ∀ x y, shift (add n x y) = add n (shift x) (shift y))
    (covers : ∀ v, UnitDirection n v → ∃ j, j < n ∧ advance shift j u = v)
    (constant : ∀ j, j < n → ∃ b, ∀ x,
      Bool.xor (f (advance shift j (add n x u))) (f (advance shift j x)) = b)
    (atZero : f (zero n) = false) :
    ∃ mask : Cube n, ∀ x, f x = applyMask n mask x :=
  maskOfWindowDerivative n f shift u onto preserve covers constant atZero

private def conjunction (p : Cube 2) : Bool := p.1 && p.2.1

/-- The first-coordinate derivative of AND takes both Boolean values. -/
example : ¬ ∃ b, ∀ x, Bool.xor (conjunction (add 2 x (true, false, ())))
    (conjunction x) = b := by
  intro h
  obtain ⟨b, constant⟩ := h
  have low : false = b := constant (false, false, ())
  have high : true = b := constant (false, true, ())
  cases low.trans high.symm

#print axioms Golomb.Conjugacy.maskOfCoordinateDerivatives
#print axioms Golomb.Conjugacy.maskOfWindowDerivative
