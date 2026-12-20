import BitColumns

/-!
Simultaneous check of the generator coboundary identities and the
invariance of each potential on orbits. One bit position for each ordered
pair of translation matrices, one check per pair of linear parts.
-/
namespace BitColumns
open AffineRank

structure Entry where
  low : Poly
  high : Poly
  pair : Poly

structure Data where
  atEdge : Matrix → Nat → Entry
  atVertex : Matrix → Matrix → Pot

abbrev Word := Nat × Nat

def write (x : Entry) (a : V) : Word := (eval x.low a, eval x.high a)
def plus (x y : Word) : Word := (x.1 ^^^ y.1, x.2 ^^^ y.2 ^^^ (x.1 &&& y.1))

/-- For q=(r,s), its square translates by t=r+sr. The four positions
of the edge are a, r+sa, a+t, r+sa+t. The two binary correction terms
are placed in the upper bit only. -/
def norm (d : Data) (s h : Matrix) (j : Nat) : Word :=
  let g := d.atEdge h j
  let g' := d.atEdge (mm s h) j
  let y := add R (left s A)
  let t := add R (left s R)
  let z := plus (plus (write g A) (write g' y))
    (plus (write g (add A t)) (write g' (add y t)))
  (z.1, z.2 ^^^ eval g.pair t ^^^ eval g'.pair t)

def stepH (h : Matrix) (j : Nat) :=
  if j = 0 then h else mm h (if j = 1 then 45 else 47)
def stepA (h : Matrix) (j : Nat) : V :=
  if j = 0 then add A (K h) else A

def checks (d : Data) (s h : Matrix) (j : Nat) : Nat :=
  let w := norm d s h j
  w.1 ||| (w.2 ^^^ peval (d.atVertex s h) A ^^^
    peval (d.atVertex s (stepH h j)) (stepA h j))

def invariant (d : Data) (s h : Matrix) : Nat :=
  peval (d.atVertex s h) A ^^^ peval (d.atVertex s (mm s h)) (add R (left s A))

def singularBits : Nat := 0x842142812841111128418421428111114281284184211111000f000f000fffff

def allowed (s : Matrix) : Nat :=
  if s = oneMat then repeatRows singularBits 8 else mask 65536

def verify (d : Data) (s h : Matrix) : Bool :=
  ((invariant d s h ||| checks d s h 0 ||| checks d s h 1 ||| checks d s h 2) &&&
    allowed s) == 0

def linearParts : List Matrix := [20, 21, 22, 23, 44, 45, 46, 47, 56, 57, 58, 59, 65, 69, 73, 77, 81, 84, 91, 94, 97, 103, 106, 108, 113, 118, 120, 127, 131, 135, 139, 143, 147, 148, 154, 157, 163, 166, 169, 172, 179, 181, 184, 190, 194, 198, 202, 206, 210, 212, 217, 223, 226, 229, 235, 236, 242, 247, 248, 253]
def squareParts : List Matrix := [65, 20, 44, 56, 69, 73, 77, 81, 97, 113, 154, 166, 190, 223, 235, 247]

def verifyAt (d : Data) (s : Matrix) : Bool := linearParts.all (verify d s)
/-- The identity and one representative from each of the three orbits
of nontrivial involutions under conjugation by matrix 47. -/
def testParts : List Matrix := [65, 20, 44, 77]
def verifies (d : Data) : Bool := testParts.all (verifyAt d)

set_option maxHeartbeats 4000000 in
theorem singular_table : ∀ r : Matrix,
    singularBits.testBit r.toNat = true ↔ det r = 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem linear_complete : ∀ h : Matrix, det h = 1 → h ∈ linearParts := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem square_complete : ∀ s : Matrix, det s = 1 →
    mm s s = oneMat → s ∈ squareParts := by decide +kernel

end BitColumns
