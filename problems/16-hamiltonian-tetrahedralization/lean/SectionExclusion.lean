import Std
/- A separate kernel computation for the maximal oriented list of the
   four-neighbor exception. Run with lean -s 40000 SectionExclusion.lean. -/
namespace SectionExclusion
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


/- One bit per label and one bit per oriented triple. A face slot is in
   the upper 256 bits for negative orientation. The low and high halves
   are exchanged to request an opposite owner. -/
def bit (i : Nat) : Nat := 2^i
def name (t : Cell) : Nat := t.foldl (fun a i => a + bit i) 0
def slot (f : Cell) (d : Int) := bit (name f + if d < 0 then 256 else 0)
def opposite (m : Nat) := (m >>> 256) + ((m % (bit 256)) <<< 256)

def signedMask (t : Cell) : Nat :=
  let s := volume t
  (List.range 4).foldl (fun m i =>
    m + slot (t.erase t[i]!) (if i%2 == 0 then s else -s)) 0

def exterior := (boundary 4).foldl (fun m f =>
  let v := ((List.range 8).filter (fun i => !f.contains i)).head!
  m + slot f (det f v)) 0

abbrev Entry := Nat × Nat
def pieces : List Entry :=
  ((quads 8).filter (fun t => volume t != 0)).map fun t => (bit (name t), signedMask t)

/- These masks affect only the choice among open triples. Even an empty
   list of priorities would give a correct, slower traversal. -/
def priorities : List Nat := [
  0x20000000000000040800000200104000000000000000000000000000000000004800000000000002000000102004000000,
  0x101040000000000120000000001040000000001040000000048000000000100000012000000100104000000000012010000000012000000002080,
  0x10600001400000100000016002000000448022000000000000000000000000101040000060000000000001210600000040000280000,
  0x1000000100001001001000200000000100100104000000000000800000000000000010100000000020000100000010000000400000000004802000000]

def pick : List Nat → Nat → Nat
  | [], p => p
  | h :: t, p => if (p &&& h) == 0 then pick t p else p &&& h

def low (x : Nat) := x ^^^ (x &&& (x-1))

/- The failure marker [] in the output list records exhaustion of fuel.
   The checked census has no such leaf. -/
def visit : Nat → Nat → List Entry → List (List Entry)
  | 0, _, _ => [[]]
  | k+1, used, taken =>
    let o := opposite used
    let todo := o ^^^ (used &&& o)
    if todo == 0 then [taken] else
      let h := low (pick priorities todo)
      pieces.flatMap fun t =>
        if (t.2 &&& h) == 0 || (t.2 &&& used) != 0 then []
        else visit k (used ||| t.2) (t :: taken)

def results := visit 16 exterior []
def histogram :=
  (List.range' 5 9).map fun n => (results.filter (fun r => r.length == n)).length

theorem census :
    pieces.length = 66 ∧ results.length = 85 ∧
    histogram = [1,4,12,16,20,16,9,6,1] := by decide +kernel

/- The four exterior arcs are vertices numbered 256 to 259. -/
def marks : List (List Cell) :=
  [[[1,2,4],[1,3,4]], [[0,2,5],[0,3,5]],
   [[0,1,6],[0,3,6]], [[0,1,7],[1,2,7]]]

def symbols : List Entry :=
  (List.range 4).map fun i =>
    let q := marks[i]!.foldl (fun n f => n + bit (name f)) 0
    (bit (256+i), q ||| opposite q)

def graph (L : List Entry) :=
  let vertices := L ++ symbols
  vertices.map fun v =>
    let flip := opposite v.2
    (v.1, vertices.foldl (fun acc w =>
      if v.1 != w.1 && (flip &&& w.2) != 0 then acc ||| w.1 else acc) 0)

def dropBit (x : Nat) := x &&& (x-1)
def pair (x : Nat) : Bool := dropBit x != 0 && dropBit (dropBit x) == 0
def allBits (G : List Entry) := G.foldl (fun m v => m ||| v.1) 0
def remove (x y : Nat) := x ^^^ (x &&& y)

def cut (G : List Entry) :=
  let forced := allBits (G.filter (fun v => pair v.2))
  let saturated := allBits (G.filter (fun v => pair (v.2 &&& forced)))
  G.map fun v =>
    (v.1, if (v.1 &&& forced) != 0 then v.2
      else if (v.1 &&& saturated) != 0 then v.2 &&& forced else remove v.2 saturated)

def badDegrees (G : List Entry) : Bool :=
  let forced := allBits (G.filter (fun v => pair v.2))
  G.any fun v => dropBit v.2 == 0 || dropBit (dropBit (v.2 &&& forced)) != 0

def reach (G : List Entry) : Nat → Nat → Nat
  | 0, m => m
  | n+1, m =>
      let q := G.foldl (fun s w => if (w.1 &&& s) == 0 then s else s ||| w.2) m
      if q == m then m else reach G n q

def failure (L : List Entry) : Nat :=
  let G := graph L
  if G.any (fun v => dropBit v.2 == 0) then 1
  else
    let H := cut G
    let K := cut H
    if badDegrees G || badDegrees H || badDegrees K then 2
    else if reach K K.length (bit 256) != allBits K then 3 else 0

def counts := (List.range 4).map fun r =>
  (results.filter (fun L => failure L == r)).length

theorem elimination : counts = [0,53,28,4] := by decide +kernel

#print axioms census
#print axioms elimination
end SectionExclusion
