import Lean

/-!
The two tables for adjacent degree-five sites. Elaboration reads only the
positive path certificates. Mesh operations, virtual requests, label checks
and coverage tests are closed Lean definitions, evaluated by the kernel.

Sites are 6 and 7, the pole is 8. A simplex is represented by a mask with
one bit per vertex. Even abstract triangles are written with the pole bit.
In a pair of terminal labels the number 6 denotes a free end.
-/
open Lean
namespace NeighborRoutes

abbrev Cells := List Nat
abbrev Links := List (Nat × Nat)
abbrev Row := Links × Nat × List Cells
abbrev Data := Cells × List Row
abbrev Case := Nat × Cells × List Cells

def bit (i : Nat) : Nat := 2^i
def mask (l : List Nat) := l.foldl (· ||| ·) 0
def setOfLabels (l : List Nat) := mask (l.map bit)

private def digit (c : Char) : IO Nat := do
  if c == '*' then return 6
  let some n := (String.singleton c).toNat? | throw (IO.userError "expected digit")
  return n

private def simplex (s : String) : IO Nat := do
  let t ← s.toList.mapM digit
  if t.length != 4 || t.eraseDups != t || t.any (8 < ·) then
    throw (IO.userError s)
  return setOfLabels t

private def link (s : String) : IO (Nat × Nat) := do
  let [i,j] ← s.toList.mapM digit | throw (IO.userError s)
  return (i,j)

private def loadOrders : IO (List Data) := do
  let txt ← IO.FS.readFile "../neighbors/orders.txt"
  let mut result := []
  let mut shape := []
  let mut rows := []
  for line in txt.splitOn "\n" do
    if line.isEmpty then continue
    if !line.startsWith " " then
      if !shape.isEmpty then result := (shape,rows) :: result
      shape ← (line.splitOn " ").tail.mapM simplex
      rows := []
    else
      let k :: n :: path := ((line.drop 2).splitOn " ") | throw (IO.userError line)
      let some i := n.toNat? | throw (IO.userError n)
      let walks ← ((String.intercalate " " path).splitOn " / ").mapM fun p =>
        (p.splitOn " ").mapM simplex
      rows := ((← (k.splitOn "/").mapM link),i,walks) :: rows
  return ((shape,rows) :: result).reverse

elab "readNeighborOrders%" : term => do
  pure (toExpr (← loadOrders))

def data : List Data := readNeighborOrders%

set_option maxHeartbeats 0
set_option maxRecDepth 80000

def contains (t face : Nat) := (t &&& face) == face
def bits (t : Nat) := ((List.range 9).map bit).filter (contains t)
def dropLow (x : Nat) := x &&& (x-1)
def touch (a b : Nat) :=
  let z := dropLow (dropLow (a &&& b))
  z != 0 && dropLow z == 0

def port (n i : Nat) := setOfLabels [8,i,(i+1)%n]
def meets (n i t : Nat) := i == 6 || (i < n && contains t (port n i))

def walk (n : Nat) (k : Nat × Nat) (w : Cells) :=
  !w.isEmpty && meets n k.1 (w.headD 0) && meets n k.2 (w.getLastD 0) &&
    (w.zipWith touch w.tail).all id

def index (i j : Nat) := bit (7 * min i j + max i j)
def keyMask (r : Links) := mask (r.map fun (i,j) => index i j)

def rowOK (n : Nat) (pool : List Cells) (r : Row) :=
  let (key,i,paths) := r
  let cells := paths.flatten
  let goal := pool[i]?.getD []
  let labels := (r.1.flatMap (fun (e : Nat × Nat) => [e.1,e.2])).filter (· != 6)
  let pairs := r.1.map (fun (e : Nat × Nat) => index e.1 e.2)
  labels == labels.eraseDups && pairs == pairs.eraseDups &&
    paths.length == key.length && (key.zipWith (walk n) paths).all id &&
    goal.length == cells.length && cells.eraseDups == cells &&
    goal.all cells.contains && goal.eraseDups == goal

/- A second generation of all maximally specified requests. For each
subset of the internal edges, compute its components. At a triangle take
as many port labels as can be used and fill remaining end slots with 6. -/
def subsets {α} : List α → List (List α)
  | [] => [[]]
  | x :: t =>
    let rest := subsets t
    rest ++ rest.map (x :: ·)

def choices (n : Nat) (used : Links) (x : Nat) : List Cells :=
  let deg := (used.filter fun (a,b) => x == a || x == b).length
  let k := 2-deg
  let ends := (List.range n).filter fun j => contains x (port n j)
  if deg > 2 then [] else
  if ends.length ≤ k then [ends ++ List.replicate (k-ends.length) 6]
  else (subsets ends).filter fun t => t.length == k

def components (ts : Cells) (used : Links) : List Cells :=
  used.foldl (fun parts (a,b) =>
    let incident := fun (l : Cells) => l.contains a || l.contains b
    (parts.filter incident).flatten :: (parts.filter fun l => !incident l))
    (ts.map fun t => [t])

def combine (n : Nat) (used : Links) : Cells → List Cells
  | [] => [[]]
  | t :: ts => (choices n used t).flatMap fun e =>
      (combine n used ts).map (e ++ ·)


def requests (n : Nat) (ts : Cells) :=
  let edges := ts.flatMap fun a =>
    (ts.filter fun b => a < b && touch a b).map (a,·)
  (subsets edges).flatMap fun used =>
    (components ts used).foldl (fun acc cs =>
      (combine n used cs).flatMap fun u =>
        match u with
        | [a,b] => acc.map (· ||| index a b)
        | _ => []) [0]

/- Recreate the two geometric tables. The input labels here are vertices. -/
def rimX : Cells := [0,1,2,3,7]
def rimY : Cells := [3,4,5,0,6]
def sector (x a b : Nat) := setOfLabels [8,x,a,b]
def ring (x : Nat) (r : Cells) :=
  r.zipWith (sector x) (r.tail ++ r.take 1)

def cone := (ring 6 rimX ++ ring 7 rimY).eraseDups

def turn (ts : Cells) (x i : Nat) :=
  let f := setOfLabels [8,x,i]
  let u := mask (ts.filter (contains · f))
  (ts.filter fun t => !contains t f) ++ (bits f).map (u - ·)

def collapse (ts : Cells) (x : Nat) (diag : Cells := []) :=
  let e := setOfLabels [8,x]
  let z := mask (ts.filter (contains · e)) - e
  let tris := if diag.isEmpty then [z] else
    (bits (z - setOfLabels diag)).map (z - ·)
  (ts.filter fun t => !contains t e) ++
    (tris.flatMap fun f => [f + bit x,f + bit 8])

def fan (ts : Cells) (x : Nat) (rim : Cells) (i : Nat) :=
  let chain := (rim ++ rim).drop (rim.idxOf i + 1) |>.take (rim.length - 1)
  (ts.filter fun t => !contains t (bit x + bit 8)) ++
    chain.zipWith (sector i) chain.tail

def triangulations : Nat → Nat → Nat → List Cells
  | 0, _, _ => [[]]
  | fuel+1, i, j =>
    if j ≤ i+1 then [[]] else
    (List.range (j-i-1)).flatMap fun d =>
      let h := i+1+d
      (triangulations fuel i h).flatMap fun L =>
        (triangulations fuel h j).map fun R =>
          sector i h j :: (L ++ R)

def hex := triangulations 4 0 5
def pent : List Case :=
  let old := ring 6 [0,1,2,3,4]
  let one := turn old 6 0
  [1,2].map fun i =>
    (5, fan old 6 [0,1,2,3,4] 0, [old, one, collapse (turn one 6 i) 6])

def basic (i j : Nat) :=
  [cone, turn cone 6 i, turn cone 7 j, fan cone 6 rimX i, fan cone 7 rimY j]

def disjoint : List Nat := [7,8,9,14, 7,5,2,6, 4,11,10,12, 14,0,7,7]
def cross : List Nat := [7,7,12,8, 8,8,13,8, 7,7,12,7, 8,7,12,7]

def quad (ts : Cells) (x i : Nat) :=
  let one := turn ts x i
  [ts, one, collapse one x]

def tables : List Case := (List.range 16).flatMap fun k =>
  let i := k/4
  let j := (k%4+3)%6
  let d := disjoint[k]!
  let c := cross[k]!
  let D := if d == 14 then [] else
    [(6, hex[d]!, basic i j ++ [turn (turn cone 6 i) 7 j])]
  let views := [cone, fan cone 6 rimX 7] ++
    (quad (turn cone 6 7) 6 i).flatMap fun l => quad l 7 j
  D ++ [(6, hex[c]!, views)]

def overlap : List Case :=
  let b := basic 3 3
  let L := turn (turn cone 6 3) 7 3
  let R := turn (turn cone 7 3) 6 3
  [(6, hex[0]!, b ++ [L, turn L 7 4]),
   (6, hex[4]!, b ++ [R, turn R 6 2]),
   (6, hex[7]!, b ++ [turn L 6 2, turn (turn cone 6 3) 6 2])] ++
  [4,5,0,6].map fun i =>
    (6, hex[7]!, b ++ [collapse L 6 [1,7], turn (turn cone 7 3) 7 i])

/-- The additional cases with first degree four. -/
def quadRim : Cells := [0,1,2,7]
def joined (r : Cells) := (ring 6 quadRim ++ ring 7 r).eraseDups

def short : List Case :=
  let one := joined [2,3,0,6]
  let a := joined [2,3,4,0,6]
  let g := [sector 0 1 4, sector 1 3 4, sector 1 2 3]
  let h := collapse (turn a 6 7) 6
  let b := joined [2,3,4,5,0,6]
  let v := fan b 6 quadRim 0
  let first := turn b 7 2
  let last := turn (collapse (turn b 6 7) 6) 7 2
  [(4,[sector 0 1 3, sector 1 2 3],[one])] ++
  ([3,4].map fun i => (5,g,[a,turn a 7 i])) ++
  ([2,0].map fun i =>
    let t := fan a 7 [2,3,4,0,6] i
    (5,fan t 6 [0,1,2] 0,[t])) ++
  ([2,3].map fun i => (5,g,[a,collapse (turn h 7 i) 7])) ++
  ([(3,6),(4,11),(5,13)].map fun (i,k) =>
    (6,hex[k]!,[b,turn b 7 i,v,turn v 7 i])) ++
  ([(6,0),(6,1),(6,2),(6,7),(7,3)].map fun (z,i) =>
    (6,hex[6]!,[b,first,turn first z i])) ++
  [(6,hex[4]!,[b,last])]

def correct (c : Case) (s : Data) : Bool :=
  let (n,ts,pool) := c
  let actual := s.2.map (fun r => keyMask r.1)
  let expected := requests n ts
  ts.length == s.1.length && ts.all s.1.contains &&
    actual.eraseDups == actual && expected.eraseDups == expected &&
    expected.length == actual.length && expected.all actual.contains &&
    s.2.all (rowOK n pool)

def batch (k : Nat) (L : List Case) :=
  (L.zipWith correct ((data.drop k).take L.length)).all id

theorem counts : hex.length = 14 ∧ data.length = 55 ∧ pent.length = 2 ∧
    tables.length = 30 ∧ overlap.length = 7 ∧ short.length = 16 ∧
    (data.map (fun v => v.2.length)).sum = 908 := by decide +kernel

theorem pentagon : batch 0 pent = true := by decide +kernel

theorem twoTables : batch 2 tables = true := by decide +kernel

theorem remaining : batch 32 overlap = true := by decide +kernel

theorem shortPairs : batch 39 short = true := by decide +kernel

#print axioms shortPairs
#print axioms counts
#print axioms pentagon
#print axioms twoTables
#print axioms remaining

end NeighborRoutes
