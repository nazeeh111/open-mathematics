import Std

namespace TriangleBounds

/-- The two auxiliary vertices are joined, or the three form a triangle.
    The old outer walk has length L. The t spokes here are distinct. -/
theorem spoke_bound {L s h t : Nat}
    (shape : (s = 2 ∧ h = 1) ∨ (s = 3 ∧ h = 3))
    (faces : 3*(t+h+1) ≤ L+2*t+2*h+3*s) : t ≤ L+s := by
  rcases shape with b | b <;> omega

theorem triangle_free_terminals {n m t : Nat} (pos : 0 < n)
    (allEdges : m+t ≤ 2*n+2) (single : n = 1 → m = 0 ∧ t ≤ 3)
    (pair : n = 2 → m ≤ 1) (planar : 3 ≤ n → m+4 ≤ 2*n) :
    2*m+t < 4*n := by
  by_cases s : n = 1
  · specialize single s
    omega
  by_cases p : n = 2
  · specialize pair p
    omega
  specialize planar (by omega)
  omega

/-- Up to three triangles with at least two strict sites in a closed
    triangular section. The graph on n+3 vertices also has three terminal
    edges and at most four triangular regions spending a terminal side.
    The internal graph uses the bound three to allow both sides of K3. -/
theorem section_count {n m t k : Nat} (pos : 0 < n) (limit : k ≤ 3)
    (withRim : 2*(m+t+3)+8 ≤ 4*(n+3)+4+k)
    (one : n = 1 → m = 0 ∧ t ≤ 3)
    (two : n = 2 → m ≤ 1) (inside : 3 ≤ n → 2*m+8 ≤ 4*n+3) :
    2*m+t < 4*n := by
  by_cases s : n = 1
  · specialize one s
    omega
  by_cases p : n = 2
  · specialize two p
    omega
  specialize inside (by omega)
  omega

/-- The critical equality for a residual component of the disk. -/
theorem tight {n m t L r k : Nat}
    (degrees : 4*n ≤ 2*m+t) (embedding : 2*m+L+4 ≤ 4*n+r)
    (gaps : t ≤ L+2+k) (budget : r+k ≤ 2) :
    2*m+t = 4*n ∧ t = L+2+k ∧ r+k = 2 := by omega

theorem peel {n m t L r k : Nat}
    (embedding : 2*m+L+4 ≤ 4*n+r) (gaps : t ≤ L+2+k)
    (budget : r+k ≤ 1) : 2*m+t < 4*n := by omega

/-- A diamond has a shared edge uv, and tips w and z. The outside colors
    consist of a single color at each of u and v and a pair at each tip. -/
structure Outside where
  u : Bool
  v : Bool
  w : Bool × Bool
  z : Bool × Bool

structure Paint where
  u : Bool
  v : Bool
  w : Bool
  z : Bool

def hit (a b : Bool) : Nat := if a = b then 1 else 0

def contacts (a : Bool) (xs : Bool × Bool) := hit a xs.1 + hit a xs.2

/-- If the shared edge is monochromatic, both tips must have the other
    color, and each of the three components gets at most one outside
    match. Otherwise each color class is a star centered at u or v. -/
def check (a : Outside) (c : Paint) : Bool :=
  let u := hit c.u a.u
  let v := hit c.v a.v
  let w := contacts c.w a.w
  let z := contacts c.z a.z
  if c.u == c.v then
    c.u != c.w && c.u != c.z && decide (u+v ≤ 1) && decide (w ≤ 1) && decide (z ≤ 1)
  else
    decide (u + hit c.u c.w * w + hit c.u c.z * z ≤ 1) &&
    decide (v + hit c.v c.w * w + hit c.v c.z * z ≤ 1)

def tip (xs : Bool × Bool) (split : Bool) : Bool :=
  if xs.1 == xs.2 then !xs.1 else split

def paint (a : Outside) : Paint :=
  if a.u != a.v then
    ⟨!a.u, !a.v, tip a.w false, tip a.z true⟩
  else if contacts a.u a.w ≤ 1 ∧ contacts a.u a.z ≤ 1 then
    ⟨!a.u, !a.v, a.u, a.u⟩
  else
    ⟨a.u, !a.v, tip a.w (!a.u), tip a.z (!a.u)⟩

set_option maxHeartbeats 800000 in
theorem diamond (a : Outside) : check a (paint a) = true := by
  rcases a with ⟨u, v, ⟨w, x⟩, ⟨y, z⟩⟩
  cases u <;> cases v <;> cases w <;> cases x <;> cases y <;> cases z <;> rfl

#print axioms spoke_bound
#print axioms triangle_free_terminals
#print axioms section_count
#print axioms tight
#print axioms peel
#print axioms diamond
end TriangleBounds
