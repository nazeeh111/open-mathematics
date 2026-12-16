import Lean

/- Local finite tests for the paper on four contacts with coplanar points.
   The text reader constructs expressions for the inputs. Proofs below
   use kernel reduction. The sign convention is 1 negative, 2 zero,
   4 positive. Sets of signs use their bitwise union. -/
namespace FlatWindows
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

private def casesFromFile : IO (List Case) := do
  let src ← IO.FS.readFile "../flat/kernel.txt"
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

elab "readFlatWindows%" : term => do
  pure (toExpr (← casesFromFile))

def cases : List Case := readFlatWindows%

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
/- Compute candidate cells and branch on uncovered oriented faces.
   A candidate owning two contacts of one old pair can never take
   part in a switch. Remove it before enumeration. -/
abbrev Entry := Nat × Nat
def pieces (w : Case) : List Entry :=
  let (cs,_,marks,_,_,signs,_,_,_) := w
  ((quads (cs.length + 3)).zip signs).flatMap fun e =>
    if (within marks[0]! e.1 && within marks[1]! e.1) ||
       (within marks[2]! e.1 && within marks[3]! e.1) then []
    else [1,4].filterMap fun d =>
      if (e.2 &&& d) != 0 then some (bit (name e.1), signedMask e.1 d) else none

def pick : List Nat → Nat → Nat
  | [], p => p
  | h :: t, p => if (p &&& h) == 0 then pick t p else p &&& h

def visit (priority : List Nat) :
    Nat → Nat → List Entry → List Entry → List (List Entry)
  | 0, _, _, _ => [[]]
  | k+1, used, available, taken =>
    let todo := remove (opposite used) used
    if todo == 0 then [taken] else
      let h := low (pick priority todo)
      available.flatMap fun t =>
        if (t.2 &&& h) == 0 then []
        else
          let next := available.filter fun v =>
            v.1 != t.1 && (v.2 &&& t.2) == 0
          visit priority k (used ||| t.2) next (t :: taken)

def results (w : Case) :=
  let (cs,_,_,_,_,_,_,_,priority) := w
  let wall := opposite (exterior cs)
  visit priority 24 wall ((pieces w).filter fun t => (t.2 &&& wall) == 0) []

/- The two exterior path vertices are 512, 513. -/
def symbols (w : Case) : List Entry :=
  let (_,_,marks,_,_,_,_,_,_) := w
  (List.range 2).map fun i =>
    let q := slot marks[2*i]! 4 ||| slot marks[2*i+1]! 4
    (bit (512+i), q ||| opposite q)

def graph (L : List Entry) :=
  L.map fun v =>
    let flip := opposite v.2
    (v.1, L.foldl (fun acc w =>
      if v.1 != w.1 && (flip &&& w.2) != 0 then acc ||| w.1 else acc) 0)

def dropBit (x : Nat) := x &&& (x-1)
def pair (x : Nat) : Bool := dropBit x != 0 && dropBit (dropBit x) == 0
def allBits (G : List Entry) := G.foldl (fun m v => m ||| v.1) 0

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
  | k+1, m =>
      let q := G.foldl (fun s w => if (w.1 &&& s) == 0 then s else s ||| w.2) m
      if q == m then m else reach G k q

def cycle (G : List Entry) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, x, rem =>
    let nbr := ((G.find? (fun v => v.1 == x)).getD (0,0)).2
    if rem == 0 then (nbr &&& bit 512) != 0
    else if (nbr &&& rem) == 0 then false
    else G.any fun v => (nbr &&& rem &&& v.1) != 0 && cycle G k v.1 (rem ^^^ v.1)

def rejects (w : Case) (L : List Entry) : Bool :=
  if L.isEmpty then false else
    let G := graph (symbols w ++ L)
    let H := cut G
    let K := cut H
    let M := cut K
    badDegrees G || badDegrees H || badDegrees K || badDegrees M ||
      reach M M.length (bit 512) != allBits M ||
      !cycle M (M.length + 1) (bit 512) (allBits M ^^^ bit 512)

def check (w : Case) (n : Nat) :=
  let L := results w
  L.length == n && L.all (rejects w)

def sizes : List Nat := [8,7,30,23,50,55,280]
def negative := (cases.drop 25).zip sizes

theorem inputs : cases.length = 32 ∧ negative.length = 7 := by decide +kernel

theorem excludeQ : check cases[25]! 8 = true := by decide +kernel
#print axioms excludeQ

theorem excludeR : check cases[26]! 7 = true := by decide +kernel
#print axioms excludeR

theorem excludeS : check cases[27]! 30 = true := by decide +kernel
#print axioms excludeS

theorem excludeT : check cases[28]! 23 = true := by decide +kernel
#print axioms excludeT

theorem excludeU : check cases[29]! 50 = true := by decide +kernel
#print axioms excludeU

theorem excludeV : check cases[30]! 55 = true := by decide +kernel
#print axioms excludeV

theorem excludeW : check cases[31]! 280 = true := by decide +kernel
#print axioms excludeW

end FlatWindows
