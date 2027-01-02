import Std

/-!
# Axial radius three

The calculations below concern the specific set Y. They test determinants,
barycentric signs and the directed steps of two lists. The interpretation
of those signs, the coverage and intersection checks, and the optimization
over all meshes and viewpoints are separate arguments in the paper.
-/

namespace InnerAxes

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

structure Point where
  x : Int
  y : Int
  z : Int

def sites : List Point :=
  [⟨-3, 0, 0⟩, ⟨3, 0, 0⟩, ⟨0, -3, 0⟩, ⟨0, 3, 0⟩, ⟨0, 0, -3⟩, ⟨0, 0, 3⟩,
   ⟨-2, -2, -2⟩, ⟨-2, -2, 2⟩, ⟨-2, 2, -2⟩, ⟨-2, 2, 2⟩,
   ⟨2, -2, -2⟩, ⟨2, -2, 2⟩, ⟨2, 2, -2⟩, ⟨2, 2, 2⟩]

def site (i : Nat) : Point := sites[i]?.getD ⟨0, 0, 0⟩

structure Cell where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, BEq

def quadruples : List Cell :=
  (List.range 14).flatMap fun d =>
    (List.range d).flatMap fun c =>
      (List.range c).flatMap fun b =>
        (List.range b).map fun a => ⟨a, b, c, d⟩

def side (i j k : Nat) (p : Point) (w : Int) : Int :=
  let a := site i
  let b := site j
  let c := site k
  let u := b.x - a.x
  let v := b.y - a.y
  let z := b.z - a.z
  let r := c.x - a.x
  let s := c.y - a.y
  let t := c.z - a.z
  (v*t - z*s) * (p.x - w*a.x) +
  (z*r - u*t) * (p.y - w*a.y) +
  (u*s - v*r) * (p.z - w*a.z)

def det (a b c d : Nat) : Int := side a b c (site d) 1

def Cell.weight (t : Cell) : Nat := (det t.a t.b t.c t.d).natAbs

def narrow : List Cell := quadruples.filter fun t => 0 < t.weight && t.weight < 16

theorem weights :
    sites.length = 14 ∧ quadruples.length = 1001 ∧
    (quadruples.filter (fun t => 0 < t.weight)).length = 878 ∧
    narrow.length = 84 ∧
    (narrow.filter (fun t => t.weight == 9)).length = 24 ∧
    (narrow.filter (fun t => t.weight == 12)).length = 60 ∧
    (quadruples.filter (fun t => t.weight == 16)).length = 48 := by
  decide +kernel

/-- The signs of these integers are the signs of the four barycentric
coordinates of site i in the given positive cell. The common multiplier
is the square of its determinant. -/
def coordinates (u : Cell) (i : Nat) : List Int :=
  let a := u.a
  let b := u.b
  let c := u.c
  let d := u.d
  let t := det a b c d
  [t * det i b c d, t * det a i c d, t * det a b i d, t * det a b c i]

def crosses (u : Cell) (i : Nat) : Bool :=
  let z := coordinates u i
  z.all (· != 0) && (z.filter (· < 0)).length == 1

theorem noShortFlip :
    narrow.all (fun u => (List.range 14).all (fun i => !(crosses u i))) = true := by
  decide +kernel

def old : List Cell :=
  [⟨1, 11, 12, 13⟩, ⟨3, 11, 12, 13⟩, ⟨3, 5, 11, 13⟩, ⟨3, 5, 9, 13⟩,
   ⟨3, 5, 9, 11⟩, ⟨3, 9, 11, 12⟩, ⟨6, 9, 11, 12⟩, ⟨2, 6, 11, 12⟩,
   ⟨1, 2, 11, 12⟩, ⟨1, 2, 10, 11⟩, ⟨1, 2, 10, 12⟩, ⟨2, 6, 10, 12⟩,
   ⟨4, 6, 10, 12⟩, ⟨4, 6, 9, 12⟩, ⟨3, 4, 9, 12⟩, ⟨3, 4, 8, 12⟩,
   ⟨3, 4, 8, 9⟩, ⟨4, 6, 8, 9⟩, ⟨0, 6, 8, 9⟩, ⟨0, 6, 9, 11⟩,
   ⟨0, 7, 9, 11⟩, ⟨0, 6, 7, 11⟩, ⟨2, 6, 7, 11⟩]

def lost : Cell := ⟨5, 7, 9, 11⟩
def host : Cell := ⟨0, 7, 9, 11⟩
def fresh : List Cell := [⟨0, 5, 9, 11⟩, ⟨0, 5, 7, 9⟩, ⟨0, 5, 7, 11⟩]
def repaired := old.take 20 ++ fresh ++ old.drop 21

theorem input :
    (old[20]? == some host) = true ∧ old.length = 23 ∧ repaired.length = 25 ∧
    lost.weight = 16 ∧ old.contains lost = false ∧ crosses host 5 = true ∧
    host.weight + lost.weight = (fresh.map Cell.weight).sum := by
  decide +kernel

def Cell.valid (u : Cell) : Bool :=
  u.a < u.b && u.b < u.c && u.c < u.d && u.d < sites.length && u.weight > 0

theorem volumes :
    old.all Cell.valid = true ∧ repaired.all Cell.valid = true ∧
    old.Nodup ∧ repaired.Nodup ∧
    (old.map Cell.weight).sum = 560 ∧ (repaired.map Cell.weight).sum = 576 := by
  decide +kernel

def Cell.ids (t : Cell) := [t.a, t.b, t.c, t.d]

/-- Reject a tie, an improper face contact or a nonpositive crossing
unless it is exactly the designated backward step. -/
def step (t u : Cell) (back : Bool) : Bool :=
  match t.ids.filter (fun i => u.ids.contains i),
        t.ids.filter (fun i => !u.ids.contains i),
        u.ids.filter (fun i => !t.ids.contains i) with
  | [a, b, c], [x], [y] =>
    let f := det a b c x
    let g := det a b c y
    let h := side a b c ⟨90, 49, 41⟩ 17
    f*g < 0 && h != 0 && (decide (f*h < 0) == back)
  | _, _, _ => false

def check (exceptAt : Nat) (order : List Cell) : Bool :=
  ((order.zip order.tail).zipIdx 1).all fun ((u, v), i) => step u v (i == exceptAt)

theorem directions :
    check 0 old = true ∧ check 22 repaired = true ∧
    (repaired[21]?.map Cell.ids) = some [0, 5, 7, 9] ∧
    (repaired[22]?.map Cell.ids) = some [0, 5, 7, 11] := by
  decide +kernel

end InnerAxes

#print axioms InnerAxes.weights
#print axioms InnerAxes.noShortFlip
#print axioms InnerAxes.input
#print axioms InnerAxes.volumes
#print axioms InnerAxes.directions
