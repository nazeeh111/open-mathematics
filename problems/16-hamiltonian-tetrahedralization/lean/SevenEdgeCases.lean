import Std

namespace SevenEdgeCases

/-- The six pairs are 01, 02, 03, 12, 13, 23, in that order. -/
def faces : List (List Nat) := [[0,1,3], [0,2,4], [1,2,5], [3,4,5]]

def present (mask : Fin 64) (i : Nat) : Bool := mask.val.testBit i

def counts (mask : Fin 64) : List Nat :=
  faces.map fun f => (f.filter (present mask)).length

def axes (mask : Fin 64) : Nat := ((List.range 6).filter (present mask)).length

def internal (mask : Fin 64) : Nat := ((counts mask).filter (· ≥ 1)).length

def shared (mask : Fin 64) : Nat := ((counts mask).filter (· ≥ 2)).length

def full (mask : Fin 64) : Bool := (counts mask).contains 3

/-- (number of interior pairs, number of faces carrying at least two,
whether a triangle has all three pairs). -/
def pattern (mask : Fin 64) : Nat × Nat × Bool :=
  (axes mask, shared mask, full mask)

def cubicPatterns : List (Nat × Nat × Bool) := [(2,1,false), (3,3,false)]

def quarticPatterns : List (Nat × Nat × Bool) :=
  [(2,0,false), (3,1,true), (3,2,false), (4,3,true),
   (4,4,false), (5,4,true), (6,4,true)]

theorem cubic_cases : ∀ mask : Fin 64,
    internal mask = 3 → pattern mask ∈ cubicPatterns := by decide +kernel

theorem quartic_cases : ∀ mask : Fin 64,
    internal mask = 4 → pattern mask ∈ quarticPatterns := by decide +kernel

theorem triangle_partner : ∀ mask : Fin 64,
    full mask = true → 4 = internal mask ∧ 2 ≤ 1 + shared mask := by decide +kernel

/-- A triangle in a cell with four or more axes already costs too much
when one also charges the opposite triangle owner. -/
theorem excessive_triangle : ∀ mask : Fin 64, full mask = true → 4 ≤ axes mask →
    5 < 1 + shared mask + 2 := by decide +kernel

/-- Translate the incidence count into the deficit at rank seven. -/
theorem deficit (b3 b4 links direct short order : Nat)
    (degree : b3 + 2*b4 = 12) (incidence : 2*links = 3*b3 + 4*b4)
    (orderCount : order + 2*short + 4*direct = b3 + 4*links) (large : 50 ≤ order) :
    b4 + 2*direct + short ≤ b3 + 5 := by omega

/-- Bounds on separate three-spoke centers and zero gaps in the presence
of an opposite-edge cell. -/
theorem stars (pinch center gap short : Nat) (p : 0 < pinch) (c : 0 < center)
    (budget : pinch + 2*center + 2*gap + short ≤ 5) :
    center ≤ 2 ∧ gap ≤ 1 ∧ (center = 2 → pinch = 1 ∧ gap = 0 ∧ short = 0) := by
  omega

#print axioms cubic_cases
#print axioms quartic_cases
#print axioms triangle_partner
#print axioms excessive_triangle
#print axioms deficit
#print axioms stars

end SevenEdgeCases
