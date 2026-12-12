import Lean

/- Kernel audit of the finite section calculations in section-routing.tex.
   The original coordinates are included directly. No solver is invoked. -/
open Lean
namespace SectionRouting

abbrev Point := Int × Int × Int
abbrev Cell := List Nat
def points : List Point :=
  [(0,0,0), (13893,0,0), (0,13893,0), (0,0,13893),
   (4125,6468,4125), (-825,4125,6468), (4210,-842,4210), (6315,4210,-842)]

def minus (x y : Point) : Point :=
  (x.1-y.1, x.2.1-y.2.1, x.2.2-y.2.2)

def det (f : Cell) (v : Nat) : Int :=
  let a := points[f[0]!]!
  let (x,y,z) := minus points[f[1]!]! a
  let (d,e,g) := minus points[f[2]!]! a
  let (r,s,t) := minus points[v]! a
  x*(e*t-g*s) + y*(g*r-d*t) + z*(d*s-e*r)

def volume (t : Cell) : Int := det t t[3]!

def triples (n : Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (a < ·)).flatMap fun b =>
      ((List.range n).filter (b < ·)).map fun c => [a,b,c]

def quads (n : Nat) :=
  (triples n).flatMap fun f =>
    ((List.range n).filter (f[2]! < ·)).map fun i => f ++ [i]

def core := [0,1,2,3]
def neighbor (i : Nat) := core.erase i ++ [i+4]

def faces (t : Cell) := t.map t.erase

def boundary (k : Nat) :=
  core.flatMap fun i =>
    if i < k then (core.erase i).map (neighbor i).erase else [core.erase i]

def supporting (n : Nat) (f : Cell) : Bool :=
  (List.range n).all (fun i => 0 ≤ det f i) ||
  (List.range n).all (fun i => det f i ≤ 0)

def planeTest (k : Nat) : Bool :=
  let n := k+4
  let bd := boundary k
  (triples n).all (fun f => supporting n f == bd.contains f) &&
  bd.all fun f => (List.range n).all fun j => (det f j == 0) == f.contains j

def code (f : Cell) := f.foldl (fun n x => 10*n+x) 0
def word (n : Nat) := [n/1000,n/100%10,n/10%10,n%10]

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem exactInput : planeTest 3 ∧ planeTest 4 ∧
    volume core > 0 ∧ (quads 8).length = 70 ∧
    (((quads 8).filter fun t => volume t == 0).map code) = [246,1357,2567,3467] ∧
    volume (word 1456) < 0 ∧ volume (word 457) > 0 ∧ volume (word 4567) < 0 ∧
    ((boundary 4).map (fun f => (det f 0).natAbs)).sum = 3325077139923 := by
  decide +kernel

/- The reader only decodes labels. 10000 to 10003 denote exterior paths. -/
abbrev Row := List Nat × List Int × List Nat

private def parseStep (s : String) : IO Nat := do
  let i := ["A","B","C","D"].idxOf s
  if i < 4 then return 10000 + i
  if let some n := s.toNat? then return n
  throw <| IO.userError s

private def parseSign (s : String) : IO Int := do
  if let some n := (s.drop 1).toNat? then
    return if s.startsWith "-" then -(n : Int) else n
  throw <| IO.userError s

private def loadRows : IO (List Row) := do
  let data ← IO.FS.readFile "../sections/routes.txt"
  let mut acc := []
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    let [lhs,rhs] := line.splitOn " | " | throw <| IO.userError line
    let b :: signs := lhs.splitOn " " | throw <| IO.userError line
    let c ← b.toList.mapM fun ch => parseStep (String.singleton ch)
    let req ← (signs.filter (· != ".")).mapM parseSign
    let seq ← (rhs.splitOn " ").mapM parseStep
    acc := (c, req, seq) :: acc
  return acc.reverse

elab "readSectionRows%" : term => do
  let rows ← loadRows
  pure (toExpr rows)

def rows : List Row := readSectionRows%

def marks (c : List Nat) (i : Nat) :=
  ((core.erase i).erase c[i]!).map (neighbor i).erase

def within (f t : Cell) := f.all t.contains

def adjacent (s t : Nat) : Bool :=
  s < 10000 && t < 10000 && ((word s).filter (word t).contains).length == 3

def checkWalk (c seq : List Nat) : Bool :=
  (seq.filter (10000 ≤ ·)).length == c.length &&
  (List.range c.length).all (fun i => seq.contains (10000+i)) &&
  (List.range seq.length).all fun j =>
    let x := seq[j]!
    let a := seq[(j+seq.length-1)%seq.length]!
    let b := seq[(j+1)%seq.length]!
    if x < 10000 then b ≥ 10000 || adjacent x b
    else
      let M := marks c (x-10000)
      a < 10000 && b < 10000 &&
      ((within M[0]! (word a) && within M[1]! (word b)) ||
       (within M[1]! (word a) && within M[0]! (word b)))

def required (req : List Int) (t : Cell) : Int :=
  let n := (code t : Int)
  if req.contains n then 1 else if req.contains (-n) then -1 else 0

def rowTest (row : Row) : Bool :=
  let (c,req,seq) := row
  let k := c.length
  let bd := boundary k
  let cells := (seq.filter (· < 10000)).map word
  let orient := fun t =>
    let s := required req t
    if s == 0 then (volume t).sign else s
  let sides := cells.flatMap fun t =>
    (List.range 4).map fun i =>
      (code (t.erase t[i]!), if i%2 == 0 then orient t else -orient t)
  let outside := bd.map fun f =>
    let a := ((List.range (k+4)).filter fun i => !f.contains i).head!
    (code f, -(det f a).sign)
  (k == 3 || k == 4) && seq.length == seq.eraseDups.length &&
  ((List.range k).all fun i => c[i]! < 4 && c[i]! != i) &&
  checkWalk c seq && req.all (fun d => cells.contains (word d.natAbs)) &&
  cells.all (fun t =>
    (quads (k+4)).contains t && orient t != 0 &&
    ((required req t == 0) == (bd.any (fun f => within f t) || t == core ||
      (List.range k).any (fun i => neighbor i == t)))) &&
  sides.eraseDups.length == sides.length && outside.all sides.contains &&
  sides.all (fun e => sides.contains (e.1,-e.2) != outside.contains e)

theorem checkTable : rows.length = 21 ∧ rows.all rowTest := by decide +kernel

def permutations4 : List (List Nat) :=
  core.flatMap fun i => (core.erase i).flatMap fun j =>
    ((core.erase i).erase j).map fun h => [i,j,h,6-i-j-h]

def allCenters (k : Nat) : List (List Nat) :=
  (List.range k).foldl (fun words i =>
    words.flatMap fun L => (core.erase i).map fun x => L ++ [x]) [[]]

def orbit (k : Nat) : Bool :=
  (allCenters k).all fun c => permutations4.any fun p =>
    (p.take k).all (· < k) &&
    rows.any (fun r => r.1 == (p.take k).map (fun i => p.idxOf c[i]!))

theorem exhaustiveOrbits : (allCenters 3).length = 27 ∧
    (allCenters 4).length = 81 ∧ orbit 3 ∧ orbit 4 := by decide +kernel

#print axioms exactInput
#print axioms checkTable
#print axioms exhaustiveOrbits
end SectionRouting
