import CubeFaces

open Golomb.Moments

example (n : Nat) (f : Cube n → Bool)
    (even : EveryFaceEven n f) (atZero : f (zero n) = false) :
    ∃ mask : Cube n, ∀ vertex, f vertex = applyMask n mask vertex :=
  homogeneousOfEvenFaces n f even atZero

example (n : Nat) (f : Cube n → Bool)
    (even : EveryFaceEven n f) (atZero : f (zero n) = false)
    (x y : Cube n) : f (add n x y) = Bool.xor (f x) (f y) :=
  additiveOfEvenFaces n f even atZero x y

/-- AND has an odd two-face even though its value at zero vanishes. -/
example : ¬ EveryFaceEven 2 (fun p => p.1 && p.2.1) := by
  intro even
  have bad := even.2.2 (false, ()) (true, ()) (Or.inl ⟨by decide, rfl⟩)
  cases bad

/-- The first and third coefficients of this mask are one. -/
example : applyMask 3 (true, false, true, ()) (true, true, false, ()) = true :=
  rfl

#print axioms Golomb.Moments.homogeneousOfEvenFaces
#print axioms Golomb.Moments.additiveOfEvenFaces
