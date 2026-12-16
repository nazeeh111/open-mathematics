import StarRoutes

/-!
Exact integer test for the aligned examples in neighboring-stars.tex.
A cell is represented by its set of labels (a nine- or ten-bit mask).
For the signed search on labels 0..8, a face has two slots. The slot
numbers are the mask itself and that number plus 512, with the higher
one for a positive determinant of the sorted face followed by its owner.
-/
namespace NeighborExclusion
open StarRoutes

set_option maxHeartbeats 0
set_option maxRecDepth 80000

abbrev Point := Int × Int × Int
abbrev Entry := Nat × Nat

/-- The row at 8 has third homogeneous coordinate zero, all others one.
Record the first, second and fourth coordinates. -/
def points : List Point :=
  [(0,0,36052),(119,-60,13880),(310,-250,26145),(200,0,1),
   (960,420,42970),(1100,490,300001),(160,-30,1),(160,70,1),
   (0,0,1),(550,246,300001)]

def sub (a b : Point) : Point := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)

def det (q : Cells) : Int :=
  let rows := (q.erase 8).map (fun i => points[i]!)
  let a := rows[0]!
  let (u,v,w) := sub rows[1]! a
  let (x,y,z) := sub rows[2]! a
  if q.contains 8 then
    if (q.idxOf 8)%2 == 1 then u*y-v*x else v*x-u*y
  else
    let (r,s,t) := sub rows[3]! a
    u*(y*t-s*z) - v*(x*t-r*z) + w*(x*s-r*y)

def triples (n : Nat) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).flatMap fun j =>
      ((List.range n).filter (j < ·)).map fun k => [i,j,k]

def quads (n : Nat) :=
  (triples n).flatMap fun f =>
    ((List.range n).filter (f[2]! < ·)).map fun i => f ++ [i]

def label (q : Cells) := (q.map bit).sum

def hull (n : Nat) :=
  ((triples n).filter fun f =>
    let signs := ((List.range n).filter fun i => !f.contains i).map (fun i => det (f ++ [i]))
    signs.all (0 ≤ ·) || signs.all (· ≤ 0)).map label

def expected : Cells :=
  [[0,1,2],[0,1,6],[0,2,8],[0,5,7],[0,5,8],[0,6,7],[1,2,6],
   [2,3,4],[2,3,6],[2,4,5],[2,5,8],[3,4,7],[3,6,7],[4,5,7]].map label
def more := expected.erase (label [0,5,8]) ++ [[0,5,9],[0,8,9],[5,8,9]].map label

def same (t u : Cells) :=
  t.length == u.length && t.eraseDups == t && t.all u.contains

theorem geometry :
    (quads 10).filter (fun q => det q == 0) = [[0,4,7,8]] ∧
    same (hull 9) expected ∧ same (hull 10) more := by decide +kernel

def tour : Cells :=
  [[0,1,2,8],[0,1,6,8],[0,6,7,8],[0,5,7,8],[4,5,7,8],[2,4,5,8],
   [2,3,4,8],[3,4,7,8],[3,6,7,8],[2,3,6,8],[1,2,6,8]].map label
def longer := label [0,5,8,9] :: (tour.drop 3 ++ tour.take 3)
def pull (faces : Cells) :=
  (faces.filter fun f => f &&& bit 8 == 0).map (· + bit 8)
def portAt (i : Nat) := label [8,i,(i+1)%6]

theorem traversals :
    same tour (pull expected) ∧ same longer (pull more) ∧
    (tour.zipWith touch (tour.tail ++ tour.take 1)).all id ∧
    (longer.zipWith touch longer.tail).all id ∧
    ((List.range 6).filter fun i => expected.contains (portAt i)) = [5] ∧
    ((List.range 6).filter fun i => more.contains (portAt i)) = [] := by decide +kernel

def initial : List Cells :=
  [[0,1,6,8],[1,2,6,8],[2,3,6,8],[3,4,7,8],[4,5,7,8],[0,5,7,8],
   [0,6,7,8],[3,6,7,8]]

def slots (q : Cells) :=
  let s := det q
  ((List.range 4).map fun i =>
    bit (label (q.erase q[i]!) + if (i%2 == 1) == (s > 0) then 512 else 0)).sum

def opposite (m : Nat) := (m >>> 512) + ((m % bit 512) <<< 512)
def remove (x y : Nat) := x ^^^ (x &&& y)
def wall :=
  let m := initial.foldl (fun z q => z ||| slots q) 0
  remove (opposite m) m

def pieces : List Entry :=
  ((quads 9).filter fun q => det q != 0).map fun q => (label q, slots q)

/-- Pivot order is only a heuristic. A missing preferred slot falls
back to the lowest outstanding bit. -/
def priorities : Cells :=
  [519,773,804,14,25,49,69,131,138,168,194,273,386,585,802,912,928,
   11,13,134,137,266,280,296,324,328,448,833,140,265,322,388,777,778,840,268]

def pick (m : Nat) : Cells → Nat
  | [] => m ^^^ clearLow m
  | i :: rest => if m &&& bit i == 0 then pick m rest else bit i

/-- An exhausted depth bound leaves a detectable empty row. -/
def enumerate : Nat → Nat → List Entry → Cells → List Cells
  | 0, _, _, _ => [[]]
  | n+1, used, available, chosen =>
    let pending := remove (opposite used) used
    if pending == 0 then [chosen] else
      let e := pick pending priorities
      available.flatMap fun t =>
        if t.2 &&& e == 0 then []
        else
          enumerate n (used ||| t.2)
            (available.filter fun u => t.2 &&& u.2 == 0) (t.1 :: chosen)

def census := enumerate 18 wall (pieces.filter fun t => t.2 &&& wall == 0) []
def sizes := census.map List.length

theorem eighteen :
    pieces.length = 125 ∧ census.length = 18 ∧
    sizes.count 8 = 1 ∧ sizes.count 9 = 8 ∧ sizes.count 10 = 7 ∧ sizes.count 11 = 2 ∧
    [] ∉ census ∧ (census.map (fun c => c.foldl (fun u t => u ||| bit t) 0)).Nodup := by decide +kernel

def bad : List Links := [[(0,4)],[(0,4),(1,2)],[(0,4),(2,3)]]
def faces (r : Links) := r.map fun (a,b) => (portAt a, portAt b)
def hex := triangulations 8 4 0 5

private theorem virtual :
    hex.length = 14 ∧ (hex.all fun h => bad.any fun r =>
      check h.length h (faces r)) := by decide +kernel

private theorem actual :
    (census.any fun t => bad.any fun r =>
      check t.length t (faces r)) = false := by decide +kernel

theorem exclusion {h : Cells} (hh : h ∈ hex) :
    ∃ r ∈ bad, Routing h (faces r) ∧
      ∀ t ∈ census, ¬ Routing t (faces r) := by
  obtain ⟨r,hr,a⟩ := List.any_eq_true.mp (List.all_eq_true.mp virtual.2 h hh)
  refine ⟨r,hr,sound a,?_⟩
  intro t ht ok
  have hn := List.any_eq_false.mp actual t ht
  exact hn (List.any_eq_true.mpr ⟨r,hr,complete ok⟩)

#print axioms geometry
#print axioms traversals
#print axioms eighteen
#print axioms exclusion
end NeighborExclusion
