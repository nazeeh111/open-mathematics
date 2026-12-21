import Std

/-! Integer certificate format for the five- and six-check problems. -/
namespace AJT.Cubic

/-- A circular type and its signed multiplier, with the final letter in {0,1}. -/
abbrev Entry := Nat × Nat × Nat × Int

structure System where
  s : Nat
  r : Nat
  t : Nat
  g : Nat
  w : Nat
  c : Nat
  scale : Nat
  /-- Blocks in lexicographic order of the first two weights. -/
  alpha : List (List Entry)

end AJT.Cubic
