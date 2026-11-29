import Lean

namespace Golomb.Moments

/-- A cube with exactly n coordinates, in order from head to tail. -/
def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def zero : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (false, zero n)

/-- Two vertices differ in exactly one coordinate. -/
def Edge : (n : Nat) → Cube n → Cube n → Prop
  | 0, _, _ => False
  | n+1, (b, x), (c, y) => (b ≠ c ∧ x = y) ∨ (b = c ∧ Edge n x y)

/-- Each slice has even parity on its two-faces. A face using the head
    coordinate is specified by an edge in the tail cube. -/
def EveryFaceEven : (n : Nat) → (Cube n → Bool) → Prop
  | 0, _ => True
  | n+1, f =>
    EveryFaceEven n (fun x => f (false, x)) ∧
    EveryFaceEven n (fun x => f (true, x)) ∧
    ∀ x y, Edge n x y →
      Bool.xor (Bool.xor (f (false, x)) (f (true, x)))
        (Bool.xor (f (false, y)) (f (true, y))) = false

/-- The homogeneous form with coefficients recorded in the mask. -/
def applyMask : (n : Nat) → Cube n → Cube n → Bool
  | 0, _, _ => false
  | n+1, (coefficient, mask), (bit, vertex) =>
    Bool.xor (coefficient && bit) (applyMask n mask vertex)

/-- Coordinatewise addition over the two-element field. -/
def add : (n : Nat) → Cube n → Cube n → Cube n
  | 0, _, _ => ()
  | n+1, (bit, x), (other, y) => (Bool.xor bit other, add n x y)

private theorem maskStep (c x y u v : Bool) :
    Bool.xor (c && Bool.xor x y) (Bool.xor u v) =
      Bool.xor (Bool.xor (c && x) u) (Bool.xor (c && y) v) := by
  cases c <;> cases x <;> cases y <;> cases u <;> cases v <;> decide

/-- Mask evaluation preserves coordinatewise addition. -/
theorem applyMask_add (n : Nat) (mask x y : Cube n) :
    applyMask n mask (add n x y) =
      Bool.xor (applyMask n mask x) (applyMask n mask y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c, tailMask⟩ := mask
    obtain ⟨b, tailX⟩ := x
    obtain ⟨d, tailY⟩ := y
    simp only [add, applyMask, ih]
    exact maskStep c b d (applyMask n tailMask tailX) (applyMask n tailMask tailY)

private theorem xorFalse {a b : Bool} (h : Bool.xor a b = false) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem exchangeXor {a b c : Bool} (h : Bool.xor a b = c) :
    b = Bool.xor c a := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem constantOnEdges (n : Nat) (g : Cube n → Bool)
    (same : ∀ x y, Edge n x y → g x = g y) (x : Cube n) :
    g x = g (zero n) := by
  induction n with
  | zero =>
    cases x
    rfl
  | succ n ih =>
    obtain ⟨bit, tail⟩ := x
    have head : g (bit, tail) = g (false, tail) := by
      cases bit
      · rfl
      · exact same _ _ (Or.inl ⟨by decide, rfl⟩)
    have along := ih (fun u => g (false, u))
      (fun u v edge => same _ _ (Or.inr ⟨rfl, edge⟩)) tail
    exact head.trans along

/-- Vanishing parity on every two-face, together with the value at zero,
    forces a homogeneous linear form on the whole cube. -/
theorem homogeneousOfEvenFaces (n : Nat) (f : Cube n → Bool)
    (even : EveryFaceEven n f) (atZero : f (zero n) = false) :
    ∃ mask : Cube n, ∀ vertex, f vertex = applyMask n mask vertex := by
  induction n with
  | zero =>
    refine ⟨(), ?_⟩
    intro vertex
    cases vertex
    exact atZero
  | succ n ih =>
    change f (false, zero n) = false at atZero
    obtain ⟨lowEven, _, across⟩ := even
    obtain ⟨mask, low⟩ := ih (fun u => f (false, u)) lowEven atZero
    let coefficient := f (true, zero n)
    refine ⟨(coefficient, mask), ?_⟩
    intro vertex
    obtain ⟨bit, tail⟩ := vertex
    cases bit
    · simpa [applyMask] using low tail
    · have parallel := constantOnEdges n (fun u => Bool.xor (f (false, u)) (f (true, u)))
        (fun x y edge => xorFalse (across x y edge)) tail
      have increment : Bool.xor (f (false, tail)) (f (true, tail)) = coefficient := by
        simpa [atZero, coefficient] using parallel
      simpa [applyMask, low tail] using exchangeXor increment

/-- The same conditional conclusion in additive form. -/
theorem additiveOfEvenFaces (n : Nat) (f : Cube n → Bool)
    (even : EveryFaceEven n f) (atZero : f (zero n) = false)
    (x y : Cube n) : f (add n x y) = Bool.xor (f x) (f y) := by
  obtain ⟨mask, form⟩ := homogeneousOfEvenFaces n f even atZero
  simpa only [form] using applyMask_add n mask x y

end Golomb.Moments
