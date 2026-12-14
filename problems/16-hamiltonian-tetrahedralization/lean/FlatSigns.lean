import Lean

/- Local finite tests for the paper on four contacts with coplanar points.
   The text reader constructs expressions for the inputs. Proofs below
   use kernel reduction. The sign convention is 1 negative, 2 zero,
   4 positive. Sets of signs use their bitwise union. -/
namespace FlatSigns
open Lean
abbrev Simplex := List Nat
abbrev Signed := Simplex × Nat
abbrev Rule := Signed × Simplex
abbrev Case := List Signed × List Simplex × List Simplex × List Signed ×
  List Rule × List Nat × List Simplex × List Simplex × List Nat

private def number (s : String) : IO Nat := do
  if let some n := s.toNat? then return n
  throw <| IO.userError s

private def domain (c : Char) : IO Nat := do
  match c with
  | '-' => return 1
  | '=' => return 2
  | '+' => return 4
  | 'l' => return 3
  | 'g' => return 6
  | '?' => return 7
  | _ => throw <| IO.userError "invalid domain"

private def words (s : String) := if s == "." then [] else s.splitOn " "
private def parseSimplex (s : String) := s.toList.mapM (number ∘ String.singleton)

private def parseSigned (s : String) : IO Signed := do
  return (← parseSimplex (s.drop 1), ← domain s.toList.head!)

private def parseStep (s : String) : IO Rule := do
  let [x,y] := s.splitOn "@" | throw <| IO.userError s
  return (← parseSigned x, ← parseSimplex y)

private def casesFromFile (filename : String) : IO (List Case) := do
  let src ← IO.FS.readFile filename
  let mut rows := []
  for line in src.splitOn "\n" do
    if line.isEmpty then continue
    let [_,cells,zeros,ports,guards,log,signs,p,q,priority] :=
      line.splitOn " | " | throw <| IO.userError line
    let w : Case := (← (words cells).mapM parseSigned,
      ← (words zeros).mapM parseSimplex,
      ← (words ports).mapM parseSimplex, ← (words guards).mapM parseSigned,
      ← (words log).mapM parseStep, ← signs.toList.mapM domain,
      ← (words p).mapM parseSimplex, ← (words q).mapM parseSimplex,
      ← (words priority).mapM number)
    rows := w :: rows
  return rows.reverse

elab "readFlatSigns%" : term => do
  pure (toExpr (← casesFromFile "../flat/kernel.txt"))

noncomputable def cases : List Case := readFlatSigns%

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def triples (n : Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (a < ·)).flatMap fun b =>
      ((List.range n).filter (b < ·)).map fun c => [a,b,c]

def quads (n : Nat) :=
  (triples n).flatMap fun f =>
    ((List.range n).filter (f[2]! < ·)).map fun i => f ++ [i]

def bit (i : Nat) : Nat := 2^i
def name (t : Simplex) : Nat := t.foldl (fun a i => a + bit i) 0
def slot (f : Simplex) (d : Nat) := bit (name f + if d == 1 then 512 else 0)
def opposite (m : Nat) := (m >>> 512) + ((m % bit 512) <<< 512)
def low (x : Nat) := x ^^^ (x &&& (x-1))
def remove (x y : Nat) := x ^^^ (x &&& y)
def within (f t : Simplex) : Bool := f.all t.contains

def signedMask (t : Simplex) (d : Nat) : Nat :=
  (List.range 4).foldl (fun m i =>
    m + slot (t.erase t[i]!) (if i%2 == 0 then d else 5-d)) 0

def exterior (cs : List Signed) :=
  let u := cs.foldl (fun s e => s ||| signedMask e.1 e.2) 0
  remove u (opposite u)
/- The sign set for a cell is stored by the three missing-bit flags. -/
def atCell (m : Nat) (c : Simplex) := 7 - ((m >>> (3*name c)) % 8)
def narrow (m : Nat) (c : Simplex) (d : Nat) :=
  m ||| ((7-d) <<< (3*name c))

def inFacet (masks : List Nat) (c : Simplex) : Bool :=
  let i := name c
  masks.any (fun v => (i &&& v) == i)

def forceWall (n wall : Nat) (masks : List Nat) :=
  (quads n).foldl (fun m c =>
    if inFacet masks c then narrow m c 2 else
    [1,4].foldl (fun a s =>
      if (signedMask c s &&& wall) != 0 then narrow a c s else a) m) 0

def initial (w : Case) (masks : List Nat) :=
  let (cs,zeros,_,guards,_,_,_,_,_) := w
  let base := forceWall (cs.length + 3) (exterior cs) masks
  let rules : List Signed := cs ++ (zeros.map (fun t => (t,2))) ++ guards
  rules.foldl (fun a (z : Signed) => narrow a z.1 z.2) base

def negSigns (s : Nat) := (s % 2)*4 + (s &&& 2) + s/4
def has (s k : Nat) : Bool := (s &&& k) != 0

def productSigns (s t : Nat) :=
  if s == 0 || t == 0 then 0 else
  (if has s 1 && has t 4 || has s 4 && has t 1 then 1 else 0) +
  (if has s 2 || has t 2 then 2 else 0) +
  (if has s 1 && has t 1 || has s 4 && has t 4 then 4 else 0)

def oppositePair (s t : Nat) : Bool :=
  has s 1 && has t 4 || has s 4 && has t 1

def possibleSum (x y z : Nat) : Bool :=
  x != 0 && y != 0 && z != 0 &&
  ((has x 2 && has y 2 && has z 2) ||
   oppositePair x y || oppositePair y z || oppositePair x z)

def ordered (m x y a b : Nat) :=
  let q := atCell m [x,y,a,b]
  let h := [decide (x>y),decide (x>a),decide (x>b),
            decide (y>a),decide (y>b),decide (a>b)]
  if (h.filter id).length % 2 == 0 then q else negSigns q

/- Try the complement of the asserted sign set. The three products in
   the Plücker equation must either all vanish or admit both signs. -/
def impossible (m : Nat) (L : Simplex) : Bool :=
  let x := L[0]!
  let y := L[1]!
  let a := L[2]!
  let b := L[3]!
  let c := L[4]!
  let d := L[5]!
  let o := ordered m x y
  !possibleSum (productSigns (o a b) (o c d))
    (productSigns (o a c) (o d b)) (productSigns (o a d) (o b c))

def applyRules (n m : Nat) : List Rule → Option Nat
  | [] => some m
  | ((t,s),r) :: tail =>
      if r.length == 6 && r.eraseDups.length == 6 && r.all (· < n) &&
         t.length == 4 && t.eraseDups.length == 4 && t.all r.contains &&
         (s == 1 || s == 4) && impossible (narrow m t (7-s)) r then
        applyRules n (narrow m t s) tail
      else none

def distinctSides (cs : List Signed) : Bool :=
  let masks := cs.map (fun t => signedMask t.1 t.2)
  (masks.foldl (fun state t =>
    (state.1 ||| t, state.2 && (state.1 &&& t) == 0)) ((0 : Nat),true)).2

def signCheck (polygonal : Bool) (w : Case) : Bool :=
  let (cs,z,marks,guards,r,final,_,_,aux) := w
  let n := cs.length + 3
  let ts := quads n
  let start := initial w (if polygonal then aux else [])
  let wall := exterior cs
  if let some m := applyRules n start r then
    n ≤ 9 && cs.contains ([0,1,2,3],4) &&
    cs.all (fun t => (t.2 == 1 || t.2 == 4) && ts.contains t.1) &&
    distinctSides cs && z.all ts.contains &&
    guards.all (fun t => ts.contains t.1 && 0 < t.2 && t.2 < 8) &&
    marks.length == 4 && marks.eraseDups.length == 4 &&
    marks.all (fun f => f.length == 3 && f.eraseDups.length == 3 &&
       f.all (· < n) && has wall (slot f 1 ||| slot f 4)) &&
    final.length == ts.length && final.all (· != 0) &&
    (ts.map (atCell m)) == final
  else false

def pathTest (p : List Simplex) :=
  (p.zip p.tail).all fun (u,v) => (u.filter v.contains).length == 3

/- Equality of the signed boundaries away from the specified polygonal
   facets. The Python replay also verifies each new oriented triangulation. -/
def wallCheck (n old new : Nat) (masks : List Nat) : Bool :=
  if masks.isEmpty then old == new else
  let permitted := (triples n).foldl (fun m t =>
    if inFacet masks t then m ||| slot t 1 ||| slot t 4 else m) 0
  remove (old ^^^ new) permitted == 0

def routeCheck (polygonal : Bool) (w : Case) : Bool :=
  let (cs,_,ends,_,_,final,p,q,aux) := w
  let n := cs.length + 3
  let ts := quads n
  let order := p ++ q
  let cells := order.map fun c => (c, final[ts.idxOf c]!)
  let fit := fun a b => within a p.getLast! && within b q.getLast!
  !p.isEmpty && !q.isEmpty &&
  pathTest p && pathTest q &&
  within ends[0]! p.head! && within ends[1]! q.head! &&
  (fit ends[2]! ends[3]! || fit ends[3]! ends[2]!) &&
  order.eraseDups.length == order.length &&
  cells.all (fun t => ts.contains t.1 && (t.2 == 1 || t.2 == 4)) &&
  distinctSides cells && wallCheck n (exterior cs) (exterior cells)
    (if polygonal then aux else [])

theorem routeOrders :
    cases.length = 32 ∧ (cases.take 25).all (routeCheck false) = true := by decide +kernel
#print axioms routeOrders

theorem domainsFirst :
    (cases.take 16).all (signCheck false) = true := by decide +kernel
#print axioms domainsFirst

theorem domainsLast :
    (cases.drop 16).all (signCheck false) = true := by decide +kernel
#print axioms domainsLast

elab "readFlatBoundary%" : term => do
  pure (toExpr (← casesFromFile "../flat/boundary-kernel.txt"))

noncomputable def extraCases : List Case := readFlatBoundary%
def extraCheck (w : Case) := signCheck true w && routeCheck true w

theorem extraSize : extraCases.length = 214 := by decide +kernel

theorem boundary1 :
    ((extraCases.drop 0).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary1

theorem boundary2 :
    ((extraCases.drop 20).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary2

theorem boundary3 :
    ((extraCases.drop 40).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary3

theorem boundary4 :
    ((extraCases.drop 60).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary4

theorem boundary5 :
    ((extraCases.drop 80).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary5

theorem boundary6 :
    ((extraCases.drop 100).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary6

theorem boundary7 :
    ((extraCases.drop 120).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary7

theorem boundary8 :
    ((extraCases.drop 140).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary8

theorem boundary9 :
    ((extraCases.drop 160).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary9

theorem boundary10 :
    ((extraCases.drop 180).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary10

theorem boundary11 :
    ((extraCases.drop 200).take 20).all extraCheck = true := by decide +kernel
#print axioms boundary11

end FlatSigns
