import Lean

/- From the lean directory use Lean 4.19.0. The elaborator reads the two
certificate files; the kernel checks the signed evaluations on the literals. -/
namespace ParallelRoundSupports
open Lean
abbrev Point := Int × Int × Int
abbrev Face := Nat × Nat × Nat

private def triple {α} (row : List α) : Except String (α × α × α) :=
  match row with
  | [x,y,z] => .ok (x,y,z)
  | _ => .error "expected a triple"

elab "supportData%" : term => do
  let p ← IO.ofExcept (Json.parse (← IO.FS.readFile "../factors/two-round-points.json"))
  let f ← IO.ofExcept (Json.parse (← IO.FS.readFile "../factors/two-parallel-rounds.json"))
  let points ← IO.ofExcept ((fromJson? p : Except String (List (List Int))) >>= List.mapM triple)
  let ts : List (List Nat) ← IO.ofExcept (f.getObjValAs? _ "facets")
  let faces ← IO.ofExcept (ts.mapM triple)
  pure (toExpr (points,faces))

def witness : List Point × List Face := supportData%
def points := witness.1
def faces := witness.2

def sub (a b : Point) : Point := (a.1-b.1, a.2.1-b.2.1, a.2.2-b.2.2)
def cross (u v : Point) : Point :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)
def dot (u v : Point) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

/-- All off-face labels have the same strict sign on the plane of the three listed points. -/
def strictSupport (f : Face) : Bool := Id.run do
  let a := points.getD f.1 (0,0,0)
  let b := points.getD f.2.1 (0,0,0)
  let c := points.getD f.2.2 (0,0,0)
  let n := cross (sub b a) (sub c a)
  let h := dot n a
  let off := fun i => i != f.1 && i != f.2.1 && i != f.2.2
  let i := ([0,1,2,3].find? off).getD 0
  let positive := h < dot n (points.getD i (0,0,0))
  return f.1 < f.2.1 && f.2.1 < f.2.2 && f.2.2 < points.length &&
    points.zipIdx.all fun (p,j) => if off j then
      (if positive then h < dot n p else dot n p < h) else dot n p == h

set_option maxRecDepth 300000
set_option maxHeartbeats 0

theorem sizes : points.length = 351 ∧ faces.length = 698 := by decide +kernel
private def supportedFrom (i : Nat) := (faces.drop i).all strictSupport = true

private theorem joinBatch (i : Nat) (first : ((faces.drop i).take 16).all strictSupport = true)
    (rest : supportedFrom (i+16)) : supportedFrom i := by
  unfold supportedFrom at *
  calc
    (faces.drop i).all strictSupport =
        (((faces.drop i).take 16 ++ (faces.drop i).drop 16).all strictSupport) := by
          rw [List.take_append_drop]
    _ = true := by rw [List.all_append, List.drop_drop, first, rest]; rfl

-- Separate declarations keep the kernel reduction cache local to each batch.
elab "certifySupportBatches" : command => do
  let tailName := fun i => mkIdent (Name.mkSimple s!"tailSupport{i}")
  let last := tailName 704
  Elab.Command.elabCommand (← `(theorem $last : supportedFrom 704 := by unfold supportedFrom; decide +kernel))
  for k in [:44] do
    let i := (43-k)*16
    let n := Syntax.mkNumLit (toString i)
    let batch := mkIdent (Name.mkSimple s!"supportBatch{i}")
    let here := tailName i
    let rest := tailName (i+16)
    Elab.Command.elabCommand (← `(theorem $batch :
      ((faces.drop $n).take 16).all strictSupport = true := by decide +kernel))
    Elab.Command.elabCommand (← `(theorem $here : supportedFrom $n :=
      joinBatch $n $batch $rest))

certifySupportBatches

theorem supported : faces.all strictSupport = true := tailSupport0

#print axioms supported
end ParallelRoundSupports
