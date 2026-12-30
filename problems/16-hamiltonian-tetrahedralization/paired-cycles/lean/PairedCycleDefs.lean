import Std

/-!
Finite sign and incidence model for cycles in a bipyramid.

Rim labels in a word run from 0 to m−1. In a tetrahedron we use 0 for A,
1 for B and i+2 for rim site i. The entries are in increasing order.
'true' means positive. A zero on an outgoing step means an ordinary face
crossing. The value i+1 means passage through exterior node i.
-/

namespace PairedCycles

abbrev Word := Nat → Nat → Nat → Nat → Bool

/-- A binary word has at most one change iff every subsequence of length
three with equal ends is constant. -/
def Between (x y z : Bool) : Prop := x = z → x = y

/-- The ten increasing triples in a list of five signs. -/
structure SingleChange (a b c d e : Bool) : Prop where
  p012 : Between a b c
  p013 : Between a b d
  p014 : Between a b e
  p023 : Between a c d
  p024 : Between a c e
  p034 : Between a d e
  p123 : Between b c d
  p124 : Between b c e
  p134 : Between b d e
  p234 : Between c d e

/-- For every five distinct labels in order, read the four-subsets in
lexicographic order. The omitted label descends from e to a. -/
def Packet (m : Nat) (w : Word) : Prop :=
  ∀ a b c d e : Nat, a < b → b < c → c < d → d < e → e < m →
    SingleChange (w a b c d) (w a b c e) (w a b d e) (w a c d e) (w b c d e)

/-- Read a cyclically ordered quadruple, taking the sign of the rotation
needed to put the labels in increasing order. The arguments are distinct
when this function is used below. -/
def cyclicRead (w : Word) (a b c d : Nat) : Bool :=
  if b < a then !(w b c d a)
  else if c < b then w c d a b
  else if d < c then !(w d a b c)
  else w a b c d

def fanSign (m : Nat) (w : Word) (i j : Nat) : Bool :=
  cyclicRead w i ((i+1)%m) ((i+j)%m) ((i+j+1)%m)

/-- The m−3 signs on (i,i+1,i+j,i+j+1), for 2 ≤ j ≤ m−2. -/
def Runs (m : Nat) (w : Word) (i : Nat) (s : Bool) : Nat → Prop
  | 0 => True
  | n+1 => fanSign m w i (n+2) = s ∧ Runs m w i s n

def Fan (m : Nat) (w : Word) (i : Nat) (s : Bool) : Prop :=
  i < m ∧ Runs m w i s (m-3)

structure Cell where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  pos : Bool
  via : Nat

def A (i j k via : Nat) : Cell := ⟨0,i+2,j+2,k+2,true,via⟩
def B (i j k via : Nat) : Cell := ⟨1,i+2,j+2,k+2,false,via⟩
def R (i j k l : Nat) (pos : Bool) : Cell := ⟨i+2,j+2,k+2,l+2,pos,0⟩

structure Face where
  i : Nat
  j : Nat
  k : Nat
  pos : Bool
deriving BEq

def Face.reverse (f : Face) : Face := { f with pos := !f.pos }

/-- Delete successive entries with alternating signs. -/
def facets (t : Cell) : List Face :=
  [⟨t.b,t.c,t.d,t.pos⟩, ⟨t.a,t.c,t.d,!t.pos⟩,
   ⟨t.a,t.b,t.d,t.pos⟩, ⟨t.a,t.b,t.c,!t.pos⟩]

/-- Boundary face at pole p, indexed by rim side i. For A the ordered
side i,i+1 has negative sign. Sorting the wraparound pair reverses it. -/
def side (m p i : Nat) : Face :=
  if i+1 = m then ⟨p,2,i+2,p == 0⟩ else ⟨p,i+2,i+3,p == 1⟩

def shape (m : Nat) (t : Cell) : Bool :=
  t.a < t.b && t.b < t.c && t.c < t.d && t.d < m+2 && 2 ≤ t.b &&
    (t.a != 0 || t.pos) && (t.a != 1 || !t.pos)

def sameCell (t u : Cell) : Bool :=
  t.a == u.a && t.b == u.b && t.c == u.c && t.d == u.d

/-- Every required boundary face occurs. The signed faces have no
duplicates and a reverse occurs exactly for a nonboundary face. -/
def cancellation (m : Nat) (tour : List Cell) : Bool :=
  let shell := (List.range m).flatMap fun i => [side m 0 i, side m 1 i]
  let faces := tour.flatMap facets
  shell.all (fun f => faces.contains f) &&
    faces.all (fun f => (faces.count f == 1) &&
      (faces.contains f.reverse != shell.contains f))

def crosses (m : Nat) (t u : Cell) : Bool :=
  if t.via = 0 then
    (facets t).any (fun f => (facets u).contains f.reverse)
  else
    let i := t.via - 1
    let a := side m 0 i
    let b := side m 1 i
    (i < m) &&
      (((facets t).contains a && (facets u).contains b) ||
       ((facets t).contains b && (facets u).contains a))

/-- The route is itself the complete tetrahedron list. Each nonzero via
value names its extra node between two successive cells, including the
closing pair. No other exterior node occurs. -/
def check (m : Nat) (tour : List Cell) : Bool :=
  let once := (List.range m).all fun i => (tour.map Cell.via).count (i+1) == 1
  (tour.length == 3*m - 7) &&
    (tour.all (shape m)) &&
    (tour.all fun t => (tour.filter (sameCell t)).length == 1) &&
    ((tour.filter fun t => t.a == 0).length == m - 2) &&
    ((tour.filter fun t => t.a == 1).length == m - 2) &&
    ((tour.filter fun t => 2 ≤ t.a).length == m - 3) &&
    once &&
    ((tour.zip (tour.drop 1 ++ tour.take 1)).all fun s => crosses m s.1 s.2) &&
    cancellation m tour

/-- The only signs left to supply are those of rim tetrahedra. The two
pole signs are checked directly by shape. -/
def Agrees (w : Word) : List Cell → Prop
  | [] => True
  | t :: rest =>
      if 2 ≤ t.a then
        w (t.a-2) (t.b-2) (t.c-2) (t.d-2) = t.pos ∧ Agrees w rest
      else Agrees w rest

def Solution (m : Nat) (w : Word) : Prop :=
  ∃ tour : List Cell, check m tour = true ∧ Agrees w tour

def UniformFan (m : Nat) (w : Word) : Prop :=
  ∃ i s, Fan m w i s

/-- The two conclusions concern the very same sign word. -/
def Result (m : Nat) (w : Word) : Prop :=
  UniformFan m w ∧ Solution m w

theorem undo {u s : Bool} (h : (!u) = s) : u = !s := by
  cases u <;> cases s <;> first | rfl | contradiction

theorem branch {P : Prop} (s : Bool) (neg : s = false → P) (pos : s = true → P) :
    P := by
  cases s
  · exact neg rfl
  · exact pos rfl

theorem conflict {x y z s : Bool} {P : Prop}
    (h : Between x y z) (a : x = s) (b : y = !s) (c : z = s) : P := by
  have impossible : s = !s := a.symm.trans ((h (a.trans c.symm)).trans b)
  cases s <;> contradiction

end PairedCycles
