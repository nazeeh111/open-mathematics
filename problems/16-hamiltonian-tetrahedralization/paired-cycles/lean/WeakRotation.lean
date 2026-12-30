import WeakDefs

/-! The three signed patterns P, S and T and their cyclic rotations. -/

namespace PairedCycles.Weak

def opposite : Sign → Sign
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

theorem reverse {x : Sign} {b : Bool} (h : opposite x = signed b) :
    x = signed (!b) := by
  cases x <;> cases b <;> first | rfl | contradiction

/-- Input offsets are increasing. Reducing modulo m puts the labels in
cyclic order. Rotate them back to increasing order, changing the sign
for odd rotations only. In particular a zero always remains zero. -/
def rotate (m : Nat) (w : Word) (i a b c d : Nat) : Sign :=
  let x := (i+a)%m
  let y := (i+b)%m
  let z := (i+c)%m
  let t := (i+d)%m
  if y < x then opposite (w y z t x)
  else if z < y then w z t x y
  else if t < z then opposite (w t x y z)
  else w x y z t

def P (w : Word) (i : Nat) (b : Bool) : Prop :=
  rotate 5 w i 0 1 2 3 = signed b ∧
  rotate 5 w i 0 1 3 4 = signed b

def S (w : Word) (i : Nat) (b : Bool) : Prop :=
  rotate 7 w i 1 4 5 6 = signed b ∧
  rotate 7 w i 0 1 4 6 = signed (!b) ∧
  rotate 7 w i 0 1 3 4 = signed (!b) ∧
  rotate 7 w i 0 1 2 3 = signed (!b)

def T (w : Word) (i : Nat) (b : Bool) : Prop :=
  rotate 7 w i 0 1 4 6 = signed (!b) ∧
  rotate 7 w i 0 1 3 4 = signed (!b) ∧
  rotate 7 w i 0 1 2 3 = signed (!b) ∧
  rotate 7 w i 0 4 5 6 = signed (!b)

def Covered5 (w : Word) : Prop := ∃ i b, i < 5 ∧ P w i b
def Covered7 (w : Word) : Prop := ∃ i b, i < 7 ∧ (S w i b ∨ T w i b)

end PairedCycles.Weak
