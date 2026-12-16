import Lean

/-!
A kernel check of the pentagonal disk used in the five-connected family.
The input reader builds closed lists of labels. All tests on these lists
are kernel reductions. Compile from the lean directory.
-/
open Lean

namespace PentagonPatch

abbrev Labels := List Nat
abbrev Paths := List Labels
abbrev Key := List (Nat × Nat)
/-- Matching, omitted triangle labels, lists of triangle paths. -/
abbrev Row := Key × Labels × Paths
abbrev Bundle := Paths × Labels × Labels × Labels × List Row × List Row × Nat × Row

private def field {α} [FromJson α] (j : Json) (k : String) : IO α :=
  IO.ofExcept (j.getObjValAs? α k)

private def readRow (j : Json) (missing : Labels) : IO Row := do
  let name : String ← field j "name"
  let mut k : Key := []
  for pair in name.splitOn "/" do
    let [a,b] := pair.toList | throw (IO.userError name)
    let some i := (String.singleton a).toNat? | throw (IO.userError name)
    let some l := (String.singleton b).toNat? | throw (IO.userError name)
    k := k ++ [(i,l)]
  return (k,missing,← field j "paths")

private def loadBundle : IO Bundle := do
  let text ← IO.FS.readFile "../pentagons/patch.json"
  let j ← IO.ofExcept (Json.parse text)
  let base : List Json ← field j "ordinary"
  let mods : List Json ← field j "modified"
  let tip : Json ← field j "apex"
  let full ← base.mapM (fun a => readRow a [])
  let near ← mods.mapM (fun a => do readRow a [← field a "omit"])
  return (← field j "faces", ← field j "removed", ← field j "rim",
    ← field j "fan", full, near, ← field tip "x", ← readRow tip [])

elab "readPentagon%" : term => do
  pure (toExpr (← loadBundle))

def cert : Bundle := readPentagon%

set_option maxHeartbeats 0
set_option maxRecDepth 80000

def faces := cert.1
def disk := (List.range 44).filter (fun i => !cert.2.1.contains i)
def rim := cert.2.2.1
def fan := cert.2.2.2.1
def ordinary := cert.2.2.2.2.1
def modified := cert.2.2.2.2.2.1
def pole := cert.2.2.2.2.2.2.1
def first := cert.2.2.2.2.2.2.2

def bit (i : Nat) := 2^i
def mask (t : Labels) := t.foldl (fun n i => n ||| bit i) 0
def same (t u : Labels) : Bool := t.length == u.length && mask t == mask u
def nextTo (i j : Nat) :=
  let v := mask faces[i]! &&& mask faces[j]!
  let w := v &&& (v-1)
  w != 0 && (w &&& (w-1)) == 0

def allPairs : List Key :=
  (List.range 5).flatMap fun i =>
    ((List.range 5).filter (i < ·)).map fun j => [(i,j)]

def doublePairs : List Key :=
  (List.range 5).flatMap fun missing =>
    let s := (List.range 5).erase missing
    let a := s[0]!
    let b := s[1]!
    let c := s[2]!
    let d := s[3]!
    [[(a,b),(c,d)],[(a,d),(b,c)]]

def forced : List Key := [
  [(1,2),(3,4)], [(0,2),(3,4)], [(0,1),(3,4)], [(0,1),(2,4)], [(0,1),(2,3)]]

def opposite := (allPairs ++ doublePairs).filter (fun k => !forced.contains k)

def onPort (i a : Nat) :=
  faces[i]!.contains rim[a]! && faces[i]!.contains rim[(a+1)%5]!

def walk (ab : Nat × Nat) (seq : Labels) :=
  !seq.isEmpty && onPort (seq.headD 44) ab.1 &&
    onPort (seq.getLastD 44) ab.2 && (seq.zipWith nextTo seq.tail).all id

def check (L : Labels) (r : Row) :=
  let (k,om,paths) := r
  same paths.flatten (L.filter (fun i => !om.contains i)) &&
    paths.length == k.length && (k.zipWith walk paths).all id

def degree (x : Nat) :=
  ((List.range 24).filter fun y => x != y &&
    disk.any fun j => faces[j]!.contains x && faces[j]!.contains y).length

def cyclic (a : Labels) := a.zip (a.tail ++ [a.headD 44])

theorem localData : faces.length = 44 ∧ cert.2.1 = [15,24,33] ∧
    rim = [13,22,18,9,4] ∧ rim.map degree = [4,5,5,5,5] ∧
    ((List.range 24).filter (fun v => !rim.contains v)).all
      (fun v => degree v == 5 || degree v == 8) ∧
    fan = [1,5,11,10,4] ∧
    same fan (disk.filter fun i => faces[i]!.contains 3) ∧
    (cyclic fan).all (fun (u,v) => nextTo u v) := by decide +kernel

theorem five : ordinary.length = 5 ∧
    ordinary.all (fun r => r.2.1.isEmpty && check disk r) ∧
    forced.all (fun k => ordinary.any fun r => r.1 == k) := by decide +kernel

theorem privateApex : pole = 7 ∧ first.1 = [(0,1)] ∧ first.2.1 = [] ∧
    check (disk.filter fun i => !faces[i]!.contains pole) first := by decide +kernel

theorem fortyFive : modified.length = 45 ∧ modified.all (fun r =>
    r.2.1.length == 1 && r.2.1.all fan.contains && check disk r) := by decide +kernel

def omissions (k : Key) : Labels :=
  (modified.filter fun r => r.1 == k).flatMap (·.2.1)

theorem choices : opposite.length = 15 ∧ opposite.all (fun k =>
    let m := omissions k
    m.length == 3 && (m.all fun i => m.count i == 1) &&
      (cyclic fan).all fun (a,b) => m.contains a || m.contains b) := by decide +kernel

/-- Numerical implication of the forest degree and component identities.
Here x counts components of the color missing the distinguished rim vertex. -/
theorem components (q l x y : Nat) (hq : q = 2 ∨ q = 4)
    (cross : 2*l = 82 + q) (count : 2*(x+y) = 2+q)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (residue : (2*x)%3 = l%3) :
    q = 4 ∧ x = 2 ∧ y = 1 := by omega

/-- bad counts patches at the apex or containing a path end, safe the
remaining black vertices, and unused all unused sides of good patches. -/
theorem linear (k r bad safe unused : Nat)
    (hb : bad ≤ 4+2*r) (hs : 2*k ≤ safe+2*bad)
    (lower : 2*safe ≤ unused) (upper : unused+bad ≤ 3*k) :
    k ≤ 6*r+12 := by omega

theorem changes (k r l h e d : Nat) (lo : k ≤ 6*r+12)
    (subpaths : 2*r ≤ 2+5*l) (owners : l ≤ 2*h)
    (edges : l ≤ 32*e) (moves : l ≤ 3*d) :
    k ≤ 15*l+18 ∧ k ≤ 30*h+18 ∧ k ≤ 480*e+18 ∧ k ≤ 45*d+18 := by omega

#print axioms localData
#print axioms five
#print axioms privateApex
#print axioms fortyFive
#print axioms choices
#print axioms components
#print axioms linear
#print axioms changes
end PentagonPatch
