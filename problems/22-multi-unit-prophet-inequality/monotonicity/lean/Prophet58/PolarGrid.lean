/-! Integer inference system for the six-selection tests.
Only the natural number operations in Lean are used in this file. -/
namespace Prophet58.Polar.Grid

def scale : Nat := 1000000000000
def denom : Nat := 1000000

def valid (M t u A v B x C : Nat) : Bool :=
  decide (t ≤ denom) && decide (u ≤ x) && decide (x ≤ v) &&
  decide (denom*x+19*t*x ≤ denom*u+19*t*v) &&
  decide ((A+19*(B+x))*denom^M+19*v*t^M ≤ 20*C*denom^M+19*x*t^M)

inductive Good (M : Nat) : Nat → Nat → Nat → Nat → Prop where
  | zero (j b : Nat) : Good M j b 0 0
  | last (j : Nat) : Good M (j+1) 0 scale 0
  | step {j b u A v B x C : Nat} (t : Nat)
      (l : Good M j (b+1) u A) (r : Good M (j+1) b v B)
      (h : valid M t u A v B x C = true) : Good M (j+1) (b+1) x C

end Prophet58.Polar.Grid
