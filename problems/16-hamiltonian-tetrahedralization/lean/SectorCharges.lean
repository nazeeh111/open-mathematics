import Std

/-!
Local counting for cycle-covers.tex. Edges are recorded in cyclic order.
A zero means no lock at this end, a one a lock at both ends, a two a
lock at this end alone. All inequalities use integral multiples of the
paper's units. No geometry, factor theorem or global packing is assumed.
-/

namespace SectorCharges

abbrev Lock := Fin 3

def valid (a b c d : Lock) : Bool :=
  (a.val + c.val > 0) && (b.val + d.val > 0)

def total (a b c d : Lock) : Nat := a.val + b.val + c.val + d.val

def crosses (a b c d : Lock) : Bool :=
  a != 0 && b != 0 && c != 0 && d != 0

/-- An available single flat spoke beside a split sector. -/
def requests (a b c d : Lock) (left right : Bool) : Bool :=
  (left && a == 2 && c != 0) || (right && b == 2 && d != 0)

/-- Contribution on the face between a and b, in half units. The gap
    between d and a is on the left and that between b and c on the right.
    A blocked request supplies 3 or 2, a transfer through a face supplies 1. -/
def capacity (a b c d : Lock) (left right : Bool) : Nat :=
  if requests a b c d left right then
    if a == 2 && b == 2 then 3 else 2
  else if crosses a b c d && a.val + b.val == 3 &&
            ((left && a == 1) || (right && b == 1)) then 1 else 0

def switchable (a b c d : Lock) (left right : Bool) : Bool :=
  !left && !right && ((a == 2 && c == 2) || (b == 2 && d == 2))

/-- Either a switch is available, a true four-site cross has at most one
    unit of excess, or the two opposite active sectors pay all excess. -/
theorem positive : ∀ (a b c d : Lock) (l r : Bool),
    valid a b c d →
    switchable a b c d l r ∨
    (crosses a b c d ∧ l = false ∧ r = false ∧ total a b c d ≤ 6) ∨
    2 * total a b c d ≤ 10 + capacity a b c d l r + capacity c d a b r l := by
  set_option maxHeartbeats 0 in
  set_option maxRecDepth 8000 in
  decide +kernel

/-- The high-charge case with the first edge unlocked. Only after the
    second edge is known to be double are the last two necessarily single. -/
theorem flank : ∀ (b c d : Lock), valid 0 b c d → 4 < total 0 b c d →
    b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    (b = 1 → c = 2 ∧ d = 2 ∧ total 0 b c d = 5) := by
  decide +kernel

/-- Cases at y if both xy and yz are double. -/
theorem corner : ∀ (c d : Lock), 4 < total 1 1 c d → crosses 1 1 c d := by
  decide +kernel

/-- The subcase when every lock on a receiving triangle at y and z is
    expensive. The first edges are xy, xz, respectively, and the second
    is yz in each word. The two entries on yz must sum to two. -/
theorem triangle (a b c d e f : Lock)
    (hv : valid 1 a b c) (hw : valid 0 d e f)
    (hy : 4 < total 1 a b c) (hz : 4 < total 0 d e f)
    (edge : a.val + d.val = 2) :
    (a = 0 ∧ b = 2 ∧ c = 2 ∧ d = 2) ∨
    (a = 1 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d = 1 ∧ e = 2 ∧ f = 2) := by
  revert a b c d e f
  set_option maxHeartbeats 0 in
  decide +kernel

/-- Reserve after all incidences of a low-charge site are provided for.
    In quarter units, each spoke has capacity 2 minus its label. -/
theorem reserve (r m : Nat) (hr : r ≥ 2) (hm : m ≤ 4) :
    (4*r - m) + (12 - 3*m) = 4*(r+3-m) := by
  omega

/-- No costs on the face of a request for three half units. -/
theorem full_request : ∀ (a b c d : Lock) (l r : Bool),
    capacity a b c d l r = 3 → a = 2 ∧ b = 2 := by
  set_option maxHeartbeats 0 in
  decide +kernel

/-- The two disjoint conflict intervals leave only the two requesting
    faces. Each has either two or fewer half units of request and one
    half unit of local costs, or three half units and no local costs. -/
theorem disjoint (m a b i j : Nat) (h : m ≤ 2)
    (ha : (a ≤ 2 ∧ i ≤ 1) ∨ (a = 3 ∧ i = 0))
    (hb : (b ≤ 2 ∧ j ≤ 1) ∨ (b = 3 ∧ j = 0)) :
    a+b+i+j ≤ 2*(2+3-m) := by
  omega

/-- Every sending corner of an internal polygon has a nonsending
    neighbor. Here s counts senders and k is the number of corners. -/
theorem polygon (k s : Nat) (hk : k ≥ 4) (hs : s ≤ 2*(k-s)) :
    s ≤ 2*(k-3) := by
  omega

#print axioms positive
#print axioms flank
#print axioms corner
#print axioms triangle
#print axioms reserve
#print axioms full_request
#print axioms disjoint
#print axioms polygon

end SectorCharges
