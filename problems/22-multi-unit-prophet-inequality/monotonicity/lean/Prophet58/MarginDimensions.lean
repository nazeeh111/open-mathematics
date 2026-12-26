import Mathlib.Data.Nat.Basic

/-! Candidate pairs for a failure of strict decrease. The natural
saturation in the width is intentional. -/
namespace Prophet58.Margin

def edge (m : ℕ) : ℕ := min (44*m-1) (8*m-1 + if m < 57 then 640 else 0)
def last (m : ℕ) : ℕ :=
  if m ≤ 2500 then edge m else min (edge m) ((2500*m-1)/(m-2500))

def rangeTest (k m : ℕ) : Prop := 13 ≤ m ∧ m < 125000 ∧ 5 ≤ k ∧ k ≤ last m

def width (m : ℕ) : ℕ :=
  if 13 ≤ m ∧ m < 125000 then last m - 4 else 0

def subtotal : ℕ → ℕ → ℕ
  | 0, m => width m
  | d+1, m => subtotal d (2*m) + subtotal d (2*m+1)

end Prophet58.Margin
