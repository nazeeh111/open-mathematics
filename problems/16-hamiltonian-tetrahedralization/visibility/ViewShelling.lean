import Std

/-!
# A shelling with one backward crossing

All coordinates, determinants and side tests use exact integers. The mesh,
the order and the viewpoint are fixed data. The verified statements below
are finite tests. The passage from their results to geometric statements
about a convex polytope is explained in the accompanying text.

Sites are numbered from 0, cells from 1. A face is listed in increasing
site order. The sign of its determinant is measured in that order.
-/

namespace ViewShelling

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

structure Point where
  x : Int
  y : Int
  z : Int

def vertices : List Point :=
  [⟨-5, 0, 0⟩, ⟨5, 0, 0⟩, ⟨0, -5, 0⟩, ⟨0, 5, 0⟩, ⟨0, 0, -5⟩, ⟨0, 0, 5⟩,
   ⟨-2, -2, -2⟩, ⟨-2, -2, 2⟩, ⟨-2, 2, -2⟩, ⟨-2, 2, 2⟩,
   ⟨2, -2, -2⟩, ⟨2, -2, 2⟩, ⟨2, 2, -2⟩, ⟨2, 2, 2⟩]

def site (i : Nat) : Point := vertices[i]?.getD ⟨0, 0, 0⟩

/-- The homogeneous point (81,74,60,3). -/
def numerator : Point := ⟨81, 74, 60⟩
def denominator : Int := 3

def masks : List Nat :=
  [8234, 554, 674, 2210, 2212, 2182, 646, 526, 1038, 5130, 5138, 5144,
   1052, 540, 792, 777, 785, 593, 596, 581, 645, 673]

structure Face where
  a : Nat
  b : Nat
  c : Nat
  deriving BEq, DecidableEq

structure Cell where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

/-- A second, expanded encoding. Its agreement with the masks is checked. -/
def cells : List Cell :=
  [⟨1, 3, 5, 13⟩, ⟨1, 3, 5, 9⟩, ⟨1, 5, 7, 9⟩, ⟨1, 5, 7, 11⟩,
   ⟨2, 5, 7, 11⟩, ⟨1, 2, 7, 11⟩, ⟨1, 2, 7, 9⟩, ⟨1, 2, 3, 9⟩,
   ⟨1, 2, 3, 10⟩, ⟨1, 3, 10, 12⟩, ⟨1, 4, 10, 12⟩, ⟨3, 4, 10, 12⟩,
   ⟨2, 3, 4, 10⟩, ⟨2, 3, 4, 9⟩, ⟨3, 4, 8, 9⟩, ⟨0, 3, 8, 9⟩,
   ⟨0, 4, 8, 9⟩, ⟨0, 4, 6, 9⟩, ⟨2, 4, 6, 9⟩, ⟨0, 2, 6, 9⟩,
   ⟨0, 2, 7, 9⟩, ⟨0, 5, 7, 9⟩]

def Cell.labels (t : Cell) : List Nat := [t.a, t.b, t.c, t.d]

def Cell.sorted (t : Cell) : Bool :=
  t.a < t.b && t.b < t.c && t.c < t.d && t.d < 14

def Cell.mask (t : Cell) : Nat := 2^t.a + 2^t.b + 2^t.c + 2^t.d

def Face.mask (f : Face) : Nat := 2^f.a + 2^f.b + 2^f.c

def Cell.faces (t : Cell) : List Face :=
  [⟨t.a, t.b, t.c⟩, ⟨t.a, t.b, t.d⟩, ⟨t.a, t.c, t.d⟩, ⟨t.b, t.c, t.d⟩]

def includes (m n : Nat) : Bool := m &&& n == n

/-- For an incident cell the unique site off the specified face. -/
def Cell.tip (t : Cell) (f : Face) : Nat :=
  if f.a != t.a then t.a else if f.b != t.b then t.b else
    if f.c != t.c then t.c else t.d

/-- The determinant with the last point in homogeneous coordinates.
With w = 1 this is the signed sixfold volume. -/
def side (f : Face) (p : Point) (w : Int) : Int :=
  let a := site f.a
  let b := site f.b
  let c := site f.c
  let bx := b.x - a.x
  let by' := b.y - a.y
  let bz := b.z - a.z
  let cx := c.x - a.x
  let cy := c.y - a.y
  let cz := c.z - a.z
  (by' * cz - bz * cy) * (p.x - w * a.x) +
  (bz * cx - bx * cz) * (p.y - w * a.y) +
  (bx * cy - by' * cx) * (p.z - w * a.z)

def Cell.volume (t : Cell) : Nat :=
  (side ⟨t.a, t.b, t.c⟩ (site t.d) 1).natAbs

theorem input :
    vertices.length = 14 ∧ cells.length = 22 ∧ cells.all Cell.sorted = true ∧
    cells.map Cell.mask = masks ∧ masks.Nodup ∧
    masks.foldl (· ||| ·) 0 = 16383 ∧ denominator > 0 := by
  decide +kernel

theorem volumes :
    (cells.map Cell.volume).all (fun n => n ≥ 20) = true ∧
    (cells.map Cell.volume).sum = 1200 := by
  decide +kernel

def faces : List Face := (cells.flatMap Cell.faces).eraseDups

def owners (f : Face) : List (Cell × Nat) :=
  (cells.zipIdx 1).filter (fun r => includes r.1.mask f.mask)

/-- All sites outside a boundary triangle are strictly on its inside. -/
def supports (f : Face) (t : Cell) : Bool :=
  let w := side f (site (t.tip f)) 1
  (List.range 14).all fun i =>
    includes f.mask (2^i) || w * side f (site i) 1 > 0

/-- Process each distinct triangle once. At a shared triangle, order
the cells as in the table, check the two opposite vertices, and compare
the viewpoint with the earlier cell. No tie is accepted. -/
def checked (f : Face) : Bool :=
  match owners f with
  | [(t, _)] => supports f t
  | [(t, i), (u, j)] =>
    let x := side f (site (t.tip f)) 1
    let y := side f (site (u.tip f)) 1
    let q := side f numerator denominator
    i < j && x * y < 0 && q != 0 &&
      ((q * x < 0) == (i == 18 && j == 19 && f == ⟨4, 6, 9⟩))
  | _ => false

theorem incidence :
    faces.length = 56 ∧
    (faces.filter (fun f => (owners f).length == 1)).length = 24 ∧
    (faces.filter (fun f => (owners f).length == 2)).length = 32 := by
  decide +kernel

theorem sidedness : faces.all checked = true := by
  decide +kernel

theorem backward :
    ((owners ⟨4, 6, 9⟩).map Prod.snd) = [18, 19] ∧
    side ⟨4, 6, 9⟩ (site 0) 1 = 60 ∧
    side ⟨4, 6, 9⟩ (site 2) 1 = -80 ∧
    side ⟨4, 6, 9⟩ numerator denominator = -1628 := by
  decide +kernel

/-- At each noninitial cell the previous one occurs at an attaching
triangle. Every earlier intersection of vertex sets is contained in
one of the attaching triangles, and exactly one or two triangles attach. -/
def attaches (old : List Nat) (t : Cell) : Bool :=
  match old with
  | [] => true
  | previous :: _ =>
    let parts := t.faces.filter fun f => old.any fun u => includes u f.mask
    (parts.length == 1 || parts.length == 2) &&
      parts.any (fun f => includes previous f.mask) &&
      old.all (fun u => parts.any fun f => includes f.mask (t.mask &&& u))

def walk (old : List Nat) : List Cell → Bool
  | [] => true
  | t :: rest => attaches old t && walk (t.mask :: old) rest

theorem order : walk [] cells = true := by
  decide +kernel

/-- A separating affine functional, with its constant term last. -/
structure Plane where
  a : Int
  b : Int
  c : Int
  d : Int

def Plane.eval (h : Plane) (i : Nat) : Int :=
  let p := site i
  h.a * p.x + h.b * p.y + h.c * p.z + h.d

/-- Positive on the first cell's private labels, negative on the
second cell's private labels, zero on the labels they share. -/
def separates (t u : Cell) (h : Plane) : Bool :=
  t.labels.all (fun i =>
    if includes u.mask (2^i) then h.eval i == 0 else h.eval i > 0) &&
  u.labels.all (fun i =>
    if includes t.mask (2^i) then h.eval i == 0 else h.eval i < 0)

def row (t : Cell) : List Cell → List Plane → Bool
  | [], [] => true
  | u :: us, h :: hs => separates t u h && row t us hs
  | _, _ => false

def pairCheck : List Cell → List (List Plane) → Bool
  | [], [] => true
  | t :: ts, ps :: rows => row t ts ps && pairCheck ts rows
  | _, _ => false

/-- Row i has a witness for each pair (i,j) with j > i, in order. -/
def witnesses : List (List Plane) :=
  [[⟨1, 1, 1, -5⟩,⟨1, 2, 1, -5⟩,⟨0, 1, 0, 0⟩,⟨0, 2, -1, 5⟩,
    ⟨0, 2, 1, 0⟩,⟨2, 3, 3, -10⟩,⟨1, 1, 2, -5⟩,⟨1, 1, 2, -5⟩,
    ⟨0, 0, 1, 0⟩,⟨0, 1, 2, 0⟩,⟨1, 0, 2, 0⟩,⟨2, 1, 2, -5⟩,
    ⟨2, 1, 2, -5⟩,⟨2, 0, 1, 0⟩,⟨2, -1, 0, 5⟩,⟨2, 2, 2, -7⟩,
    ⟨2, 2, 2, -7⟩,⟨2, 2, 2, -7⟩,⟨2, 2, 2, -7⟩,⟨2, 2, 2, -7⟩,
    ⟨2, 0, -1, 5⟩],
   [⟨2, 5, 2, -10⟩,⟨0, 1, 0, 0⟩,⟨0, 2, -1, 5⟩,⟨0, 2, 1, 0⟩,
    ⟨2, 3, 4, -10⟩,⟨2, 2, 5, -10⟩,⟨1, 1, 3, -5⟩,⟨0, 0, 1, 0⟩,
    ⟨0, 1, 2, 0⟩,⟨1, 0, 2, 0⟩,⟨2, 1, 4, -5⟩,⟨3, 2, 6, -10⟩,
    ⟨1, 0, 1, 0⟩,⟨1, 0, 1, 0⟩,⟨1, 1, 1, -2⟩,⟨1, 1, 1, -2⟩,
    ⟨1, 1, 1, -2⟩,⟨1, 1, 1, -2⟩,⟨1, 1, 1, -2⟩,⟨1, 1, 0, 0⟩],
   [⟨-2, 5, -2, 10⟩,⟨-1, 4, -2, 10⟩,⟨-2, 6, -1, 10⟩,⟨2, 0, 7, -10⟩,
    ⟨2, -1, 8, -10⟩,⟨1, 0, 4, -5⟩,⟨0, -1, 2, 0⟩,⟨0, 0, 1, 0⟩,
    ⟨0, -1, 2, 1⟩,⟨1, 0, 2, -1⟩,⟨2, -1, 6, -6⟩,⟨1, -1, 1, 2⟩,
    ⟨1, -1, 1, 2⟩,⟨1, -1, 1, 2⟩,⟨1, -1, 2, 0⟩,⟨2, -1, 6, -6⟩,
    ⟨2, -1, 6, -6⟩,⟨1, 0, 2, -2⟩,⟨3, 0, -2, 10⟩],
   [⟨0, 3, -2, 10⟩,⟨0, 1, 1, 0⟩,⟨2, -1, 6, -10⟩,⟨2, -1, 7, -10⟩,
    ⟨1, 0, 4, -5⟩,⟨0, -1, 2, 0⟩,⟨0, 0, 1, 0⟩,⟨0, -1, 2, 1⟩,
    ⟨1, 0, 2, -1⟩,⟨4, -2, 8, -11⟩,⟨1, -1, 1, 0⟩,⟨1, -1, 0, 2⟩,
    ⟨1, -1, 1, 0⟩,⟨1, -1, 1, 0⟩,⟨4, -2, 8, -11⟩,⟨4, -2, 8, -11⟩,
    ⟨2, -1, 4, -6⟩,⟨1, -1, 0, 0⟩],
   [⟨0, -2, 3, -10⟩,⟨1, -2, 4, -10⟩,⟨0, -1, 2, -5⟩,⟨0, -1, 2, -5⟩,
    ⟨0, -1, 1, -2⟩,⟨0, -1, 1, -2⟩,⟨0, -1, 1, -2⟩,⟨0, -1, 2, -5⟩,
    ⟨0, -1, 2, -5⟩,⟨0, -1, 1, -2⟩,⟨0, -1, 1, -2⟩,⟨0, -1, 1, -2⟩,
    ⟨0, -1, 1, -2⟩,⟨0, -1, 2, -5⟩,⟨0, -1, 2, -5⟩,⟨1, -2, 4, -10⟩,
    ⟨1, -1, 0, 0⟩],
   [⟨2, -2, 5, -10⟩,⟨1, -1, 3, -5⟩,⟨1, -1, 3, -5⟩,⟨0, -1, 2, 0⟩,
    ⟨0, -1, 2, 0⟩,⟨0, -1, 2, 1⟩,⟨2, -1, 4, -5⟩,⟨2, -1, 4, -5⟩,
    ⟨1, -1, 1, 0⟩,⟨1, -1, 0, 2⟩,⟨1, -1, 1, 0⟩,⟨1, -1, 1, 0⟩,
    ⟨2, -1, 4, -5⟩,⟨2, -1, 4, -5⟩,⟨3, -2, 6, -10⟩,⟨1, -1, -1, 2⟩],
   [⟨2, -2, 9, -10⟩,⟨1, -1, 5, -5⟩,⟨0, -1, 2, 0⟩,⟨0, -1, 2, 0⟩,
    ⟨0, -1, 2, 1⟩,⟨2, -1, 6, -5⟩,⟨3, -2, 10, -10⟩,⟨1, -1, 1, 2⟩,
    ⟨1, -1, 1, 2⟩,⟨1, -1, 1, 2⟩,⟨1, -1, 2, 0⟩,⟨3, -2, 10, -10⟩,
    ⟨3, -2, 10, -10⟩,⟨1, 0, 1, 0⟩,⟨1, 0, -1, 4⟩],
   [⟨0, 0, 1, 0⟩,⟨-1, -1, 3, 5⟩,⟨-1, 0, 2, 5⟩,⟨0, -1, 4, 5⟩,
    ⟨1, 0, 2, 0⟩,⟨1, 0, 1, 0⟩,⟨6, -2, 3, 10⟩,⟨4, -2, 1, 10⟩,
    ⟨2, 0, 1, 2⟩,⟨2, 0, 1, 2⟩,⟨10, 2, 3, 10⟩,⟨6, 2, -1, 10⟩,
    ⟨3, 2, -4, 10⟩,⟨2, 1, -2, 6⟩],
   [⟨-2, -2, 5, 10⟩,⟨-2, -1, 4, 10⟩,⟨-1, -2, 6, 10⟩,⟨1, 0, 1, 0⟩,
    ⟨2, 0, 1, 0⟩,⟨4, -1, 2, 5⟩,⟨2, -1, 0, 5⟩,⟨2, 0, 1, 1⟩,
    ⟨2, 0, 1, 1⟩,⟨6, 1, 2, 5⟩,⟨3, 1, -1, 5⟩,⟨2, 1, -2, 5⟩,
    ⟨1, 0, -1, 2⟩],
   [⟨-2, 0, 3, 10⟩,⟨1, 0, 1, 0⟩,⟨6, 2, -1, -10⟩,⟨4, 1, 0, -5⟩,
    ⟨2, 0, 1, 0⟩,⟨1, 0, 0, 0⟩,⟨2, 0, 1, 1⟩,⟨2, 0, 1, 1⟩,
    ⟨2, 1, 0, -1⟩,⟨1, 1, -1, 0⟩,⟨1, 1, -1, 0⟩,⟨1, 0, -1, 2⟩],
   [⟨3, 0, -2, -10⟩,⟨4, 1, -2, -10⟩,⟨2, 0, -1, -5⟩,⟨2, -2, 1, 5⟩,
    ⟨1, -1, -1, 0⟩,⟨1, 0, 0, 0⟩,⟨1, 0, 0, 0⟩,⟨2, 0, -1, -5⟩,
    ⟨1, 0, -1, -2⟩,⟨1, 0, -1, -2⟩,⟨1, -1, -1, 0⟩],
   [⟨5, 2, -2, -10⟩,⟨3, 1, -1, -5⟩,⟨1, 0, 0, 0⟩,⟨2, -1, 0, 5⟩,
    ⟨2, 1, 0, 0⟩,⟨2, 1, 0, 0⟩,⟨2, 1, 0, 0⟩,⟨1, 1, -1, 0⟩,
    ⟨1, 1, -1, 0⟩,⟨1, 0, -1, 2⟩],
   [⟨1, 0, 0, 0⟩,⟨3, -1, 1, 5⟩,⟨2, -1, 0, 5⟩,⟨4, 0, 1, 5⟩,
    ⟨4, 0, 1, 5⟩,⟨5, 1, 1, 5⟩,⟨3, 1, -1, 5⟩,⟨2, 1, -2, 5⟩,
    ⟨1, 0, -1, 2⟩],
   [⟨5, -2, 2, 10⟩,⟨4, -2, 1, 10⟩,⟨6, -1, 2, 10⟩,⟨6, -1, 2, 10⟩,
    ⟨9, 2, 2, 10⟩,⟨6, 2, -1, 10⟩,⟨3, 2, -4, 10⟩,⟨2, 1, -2, 6⟩],
   [⟨3, -2, 0, 10⟩,⟨1, 1, 0, 0⟩,⟨-1, 6, -2, -10⟩,⟨-3, 4, -2, -10⟩,
    ⟨0, 2, -1, -2⟩,⟨1, 1, -1, 2⟩,⟨1, 1, -1, 2⟩],
   [⟨-2, 3, 0, -10⟩,⟨-2, 4, -1, -10⟩,⟨-2, 2, -1, -6⟩,⟨-2, 4, -1, -10⟩,
    ⟨0, 1, -1, 0⟩,⟨0, 1, -1, 0⟩],
   [⟨-2, 5, -2, -10⟩,⟨-3, 4, -2, -10⟩,⟨-2, 6, -3, -10⟩,⟨0, 1, -1, 0⟩,
    ⟨0, 1, -1, 0⟩],
   [⟨-5, 2, -2, -10⟩,⟨0, 1, -1, 0⟩,⟨2, 3, -6, 10⟩,⟨2, 1, -4, 10⟩],
   [⟨5, 2, -2, 10⟩,⟨3, 2, -4, 10⟩,⟨2, 1, -2, 6⟩],
   [⟨2, 2, -5, 10⟩,⟨2, 1, -4, 10⟩],
   [⟨2, 0, -3, 10⟩],
   []]

theorem intersections : pairCheck cells witnesses = true := by
  decide +kernel

end ViewShelling

#print axioms ViewShelling.input
#print axioms ViewShelling.volumes
#print axioms ViewShelling.incidence
#print axioms ViewShelling.sidedness
#print axioms ViewShelling.backward
#print axioms ViewShelling.order
#print axioms ViewShelling.intersections
