import Lean

namespace Deletion84

open Lean

abbrev Face := List Nat
abbrev Point := Int × Int × Int

private def field [FromJson α] (file name : String) : IO α := do
  let value ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept (value.getObjValAs? α name)

private def source := "../hard-instance/polytope.json"
private def cert := "../degree4/deletion84-witness.json"

elab "deletionPoints%" : term => do
  let raw : List (List Int) ← field source "vertices"
  let pts ← raw.mapM fun row => do
    match row with
    | [x,y,z] => pure (x,y,z)
    | _ => throwError "coordinate row does not have three entries"
  pure (toExpr pts)

elab "deletionFaces%" : term => do
  let fs : List Face ← field source "facets"
  pure (toExpr fs)

elab "deletionWitness%" : term => do
  let d : Nat ← field cert "deleted"
  let a : Nat ← field cert "apex"
  let fs : List Face ← field cert "new_facets"
  let p : List Face ← field cert "path"
  pure (toExpr (d,a,fs,p))

def pts : List Point := deletionPoints%
def old : List Face := deletionFaces%
def record : Nat × Nat × List Face × List Face := deletionWitness%
def deleted := record.1
def apex := record.2.1
def extra := record.2.2.1
def path := record.2.2.2
def retained := (List.range 84).filter (· != deleted)
private def canonical : Face → Face
  | [a,b,c] => let lo := min a (min b c); let hi := max a (max b c)
               [lo, a+b+c-lo-hi, hi]
  | s => s
def hull := ((old.filter fun f => !f.contains deleted) ++ extra).map canonical
def bases := hull.filter fun f => !f.contains apex
def cells := path.map (apex :: ·)

def minus (a b : Point) : Point := (a.1-b.1, a.2.1-b.2.1, a.2.2-b.2.2)
def normal (p q : Point) : Point := (p.2.1*q.2.2-p.2.2*q.2.1,
  p.2.2*q.1-p.1*q.2.2,p.1*q.2.1-p.2.1*q.1)
def dot (a b : Point) : Int := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2

/-- Every other retained point lies strictly on the same side of this plane. -/
def supporting (f : Face) : Bool := match f with
  | [a,b,c] =>
    let o := pts[a]!
    let n := normal (minus (pts[b]!) o) (minus (pts[c]!) o)
    let h := dot n o
    let others := pts.zipIdx.filter (fun (_,j) => j != deleted && !f.contains j)
    (others.all fun (p,_) => dot n p < h) || (others.all fun (p,_) => h < dot n p)
  | _ => false

def linked (s t : List Nat) := (s.filter t.contains).length == 3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem data_size : deleted = 6 ∧ apex = 30 ∧ pts.length = 84 ∧ retained.length = 83 ∧
    old.length = 164 ∧ (old.filter (fun f => f.contains deleted)).length = 5 ∧
    extra = [[0,4,10],[0,9,10],[9,10,11]] := by decide +kernel

theorem full_boundary : hull.length = 162 ∧ hull.length = 2*retained.length-4 ∧
    hull.Nodup ∧ (∀ f ∈ hull, f.length = 3 ∧ f.Nodup ∧ ∀ v ∈ f, v ∈ retained) ∧
    ∀ v ∈ retained, hull.any (fun f => f.contains v) = true := by decide +kernel

theorem all_strictly_supporting : hull.all supporting = true := by decide +kernel

theorem cone_path : path.Perm bases ∧ path.length = 158 ∧ cells.Nodup ∧
    (∀ t ∈ cells, t.length = 4 ∧ t.Nodup ∧ ∀ v ∈ t, v ∈ retained) ∧
    (cells.zipWith linked (cells.drop 1)).all id = true := by decide +kernel

#print axioms data_size
#print axioms full_boundary
#print axioms all_strictly_supporting
#print axioms cone_path

end Deletion84
