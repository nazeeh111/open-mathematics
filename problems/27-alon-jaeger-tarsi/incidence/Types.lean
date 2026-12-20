import Std

/-! Integer certificate format for the five- and eight-check problems. -/
namespace AJT.Incidence

/-- A circular type and its signed multiplier, with the final letter in {0,1}. -/
abbrev Entry := Nat × Nat × Nat × Int

/-- The keys in the table of geometric constraints. -/
inductive Rule where
  | pp | zero | triple | near | total2 | fourTwo | joint | mix | pure | jone
  | mask (x y m : Nat)
  deriving Repr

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
  beta : List (Rule × Nat)

end AJT.Incidence
