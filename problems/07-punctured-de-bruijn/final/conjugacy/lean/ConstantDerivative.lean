import CubeFaces

namespace Golomb.Conjugacy

open Golomb.Moments

/-- The vectors with a single true coordinate. -/
def UnitDirection : (n : Nat) → Cube n → Prop
  | 0, _ => False
  | n+1, (bit, tail) =>
    (bit = true ∧ tail = zero n) ∨ (bit = false ∧ UnitDirection n tail)

private theorem addZero (n : Nat) (x : Cube n) : add n x (zero n) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    obtain ⟨bit, tail⟩ := x
    cases bit <;> simp [add, zero, ih]

private theorem evenFacesOfConstant (n : Nat) (f : Cube n → Bool)
    (h : ∀ direction, UnitDirection n direction → ∃ b, ∀ x,
      Bool.xor (f (add n x direction)) (f x) = b) :
    EveryFaceEven n f := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have sliced (head : Bool) : EveryFaceEven n (fun tail => f (head, tail)) := by
      apply ih
      intro direction single
      obtain ⟨b, constant⟩ := h (false, direction) (Or.inr ⟨rfl, single⟩)
      exact ⟨b, fun x => by simpa [add] using constant (head, x)⟩
    refine ⟨sliced false, sliced true, ?_⟩
    intro x y _
    obtain ⟨b, constant⟩ := h (true, zero n) (Or.inl ⟨rfl, rfl⟩)
    have across (tail : Cube n) : Bool.xor (f (false, tail)) (f (true, tail)) = b := by
      rw [Bool.xor_comm]
      simpa [add, addZero] using constant (false, tail)
    rw [across x, across y]
    cases b <;> rfl

/-- Constant derivatives along all coordinate vectors force a homogeneous mask. -/
theorem maskOfCoordinateDerivatives (n : Nat) (f : Cube n → Bool)
    (constant : ∀ direction, UnitDirection n direction → ∃ b, ∀ x,
      Bool.xor (f (add n x direction)) (f x) = b)
    (atZero : f (zero n) = false) :
    ∃ mask : Cube n, ∀ x, f x = applyMask n mask x :=
  homogeneousOfEvenFaces n f (evenFacesOfConstant n f constant) atZero

/-- A coordinate of a sliding window is obtained by iterating the shift. -/
def advance (shift : α → α) : Nat → α → α
  | 0, x => x
  | j+1, x => shift (advance shift j x)

private theorem advanceAdd (n : Nat) (shift : Cube n → Cube n)
    (preserve : ∀ x y, shift (add n x y) = add n (shift x) (shift y))
    (j : Nat) (x y : Cube n) :
    advance shift j (add n x y) = add n (advance shift j x) (advance shift j y) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [advance, ih, preserve]

/-- If the orbit of a direction supplies the coordinate basis, a constant
    derivative of the whole sliding window forces a homogeneous mask. -/
theorem maskOfWindowDerivative (n : Nat) (f : Cube n → Bool)
    (shift : Cube n → Cube n) (direction : Cube n)
    (onto : ∀ x, ∃ y, shift y = x)
    (preserve : ∀ x y, shift (add n x y) = add n (shift x) (shift y))
    (coversBasis : ∀ u, UnitDirection n u → ∃ j, j < n ∧ advance shift j direction = u)
    (constant : ∀ j, j < n → ∃ b, ∀ x,
      Bool.xor (f (advance shift j (add n x direction))) (f (advance shift j x)) = b)
    (atZero : f (zero n) = false) :
    ∃ mask : Cube n, ∀ x, f x = applyMask n mask x := by
  have iteratesOnto (j : Nat) : ∀ x, ∃ y, advance shift j y = x := by
    induction j with
    | zero => exact fun x => ⟨x, rfl⟩
    | succ j ih =>
      intro x
      obtain ⟨y, step⟩ := onto x
      obtain ⟨z, earlier⟩ := ih y
      exact ⟨z, by rw [advance, earlier, step]⟩
  apply maskOfCoordinateDerivatives n f _ atZero
  intro u single
  obtain ⟨j, within, orbit⟩ := coversBasis u single
  obtain ⟨b, fixed⟩ := constant j within
  refine ⟨b, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := iteratesOnto j x
  simpa only [advanceAdd n shift preserve, orbit] using fixed y

end Golomb.Conjugacy
