import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

/-! Integer inequalities for a piecewise bilinear comparison.
One strip consists of profiles at two consecutive times. The space
coordinate is measured in twenty-fourths, the time in 216ths. -/
namespace Prophet58.Strip

def B : ℕ := 216
def H : ℕ := 24
def width : ℕ := 96
def unit : ℕ := 300000000000
def scale : ℕ := 1000000

structure Slice where
  low : List ℕ
  mid : List ℕ
  high : List ℕ

/-- The right continuation has slope one in the original space variable. -/
def extend (v : List ℕ) (i : ℕ) :=
  (v[min i width]?).getD 0 + (unit/H)*(i-width)

def atNode (s : Slice) (j i : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => extend s.low i
  | 2 => extend s.mid i
  | _+3 => extend s.high i

/-- A common lower bound on the argument of the logarithmic profile,
in units of 1/(B H). -/
def clock (t j i : ℕ) := H*t-((4-j)*H-(i-1))

structure Jump where
  z : ℕ
  g : ℕ

def Jump.allowed (u : Jump) (m : ℕ) : Bool :=
  decide (u.g ≤ scale ∧ u.z < 256*scale ∧
    m*(256*scale+u.z)^128 ≤ B*H*(256*scale-u.z)^128 ∧
    B*H*scale ≤ B*H*u.g + m*(scale+u.z))

def rise (g : ℕ) := (scale-g)*H
def whole (g : ℕ) := rise g / scale
def part (g : ℕ) := rise g % scale

def shifted (a : Slice) (j i g : ℕ) :=
  (scale-part g) * atNode a (j-1) (i+whole g) +
    part g * atNode a (j-1) (i+whole g+1)

def excess (a : Slice) (j i g p : ℕ) :=
  shifted a j i g + H*g*atNode a j (i+1) + scale*p -
    (scale+H*g)*atNode a j i

def dual (a : Slice) (j i g p : ℕ) : Bool :=
  let q := excess a j i g p
  decide (324*unit*scale*q + 625*q^2 ≤ 90*B*unit*scale^2*p)

def ordered (a : Slice) (j i : ℕ) : Bool :=
  decide (atNode a (j-1) (i+H) ≤ atNode a j i ∧
    2 * atNode a j (i+1) ≤ atNode a j i + atNode a j (i+2))

def point (a b : Slice) (t j i : ℕ) (u : Jump) : Bool :=
  let p := atNode b j i - atNode a j i
  decide (atNode a j i ≤ atNode b j i) && ordered a j i && ordered b j i &&
    u.allowed (clock t j i) && dual a j i u.g p && dual b j i u.g p

def testRow (a b : Slice) (t j : ℕ) : ℕ → List Jump → Bool
  | i, [] => i == width+1
  | i, u :: us => point a b t j i u && testRow a b t j (i+1) us

structure Test where
  low : List Jump
  mid : List Jump
  high : List Jump

def test (t : ℕ) (a b : Slice) (e : Test) : Bool :=
  testRow a b t 1 0 e.low && testRow a b t 2 0 e.mid && testRow a b t 3 0 e.high

def check : ℕ → Slice → List (Slice × Test) → Bool
  | _, _, [] => true
  | t, a, (b,e) :: rest => test t a b e && check (t+1) b rest

def initialAt (a : Slice) (j i : ℕ) :=
  decide (3*(unit/H)*i ≤ 3*(atNode a j i+(3-j)*unit)+unit)

def initial (a : Slice) :=
  (List.range (width+1)).all (fun i => initialAt a 1 i && initialAt a 2 i && initialAt a 3 i)

def finalPoint (a : Slice) := decide (100*atNode a 3 0 ≤ 19*unit)

end Prophet58.Strip
