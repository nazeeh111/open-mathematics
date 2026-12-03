import Lean

namespace Pinning

/-- A nonvertical line through two specified points of F₂², encoded by
slope and intercept. Graph choices are uniform in the four-bit fixture. -/
def graph (a p : Nat) : Bool :=
  p.testBit 0 == ((a.testBit 0 && p.testBit 1) ^^ a.testBit 1)

def hits (p r : Nat) : Nat :=
  ((List.range 4).filter (fun a => graph a p || graph a r)).length

theorem twoPointHit : ((List.range 4).all (fun p =>
    (List.range 4).all (fun r => p == r || decide (2 ≤ hits p r)))) = true := by decide

/-- Clearing denominators in the graph-incidence second moment bound,
for a group of t selected points out of a total of at most q. -/
theorem planeBudget (q t : Nat) (h : t ≤ q) :
    t * (q + t) ≤ t * (2 * q) := by
  exact Nat.mul_le_mul_left t (by omega)

end Pinning
