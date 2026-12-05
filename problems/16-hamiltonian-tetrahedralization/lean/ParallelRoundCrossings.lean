import Lean

/- Run from the lean directory. Both coordinate and schedule fixtures become
closed data terms; the determinant signs and equalities are kernel checked. -/
namespace ParallelRoundCrossings
open Lean

abbrev Point := Int × Int × Int
abbrev Cell := List Nat

elab "readRoundPoints%" : term => do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "../factors/two-round-points.json"))
  let raw : List (List Int) ← IO.ofExcept (fromJson? j)
  let ps ← raw.mapM fun row => do
    match row with
    | [x,y,z] => pure (x,y,z)
    | _ => throwError "coordinate row must have exactly three integer entries"
  pure (toExpr ps)

elab "readOldPairs%" : term => do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "../factors/two-parallel-rounds.json"))
  let raw : Array (Array Json) ← IO.ofExcept (j.getObjValAs? _ "rounds")
  let pairs ← raw.toList.mapM fun row => row.toList.mapM fun move => do
    let old : List Cell ← IO.ofExcept (move.getObjValAs? _ "old")
    pure old
  pure (toExpr pairs)

def points : List Point := readRoundPoints%
def rounds : List (List (List Cell)) := readOldPairs%

def sub (p q : Point) : Point := (p.1-q.1, p.2.1-q.2.1, p.2.2-q.2.2)
def det (p q r : Point) : Int := p.1*(q.2.1*r.2.2-q.2.2*r.2.1)
  - p.2.1*(q.1*r.2.2-q.2.2*r.1) + p.2.2*(q.1*r.2.1-q.2.1*r.1)
def volume : List Point → Int
  | [p,q,r,s] => det (sub q p) (sub r p) (sub s p)
  | _ => 0

def cofactor (ps : List Point) (p : Point) (i : Nat) :=
  let d := volume (ps.erase p)
  if i%2 == 0 then d else -d

/-- An oriented circuit with a strict 2-versus-3 sign partition. The equal
positive masses and moments also explicitly witness a point strictly between
the two tips and strictly inside their common seam triangle. -/
def strictRadon (tips seam : Cell) : Prop :=
  let labels := tips ++ seam
  let ps := labels.map (points.getD · (0,0,0))
  let coeff := ps.zipIdx.map fun (p,i) => cofactor ps p i
  let weights := coeff.map Int.natAbs
  let m := (weights.take 2).sum
  let moments (f : Point → Int) := (weights.zip ps).map (fun (w,p) => (w:Int)*f p)
  let balanced (vals : List Int) := (vals.take 2).sum = (vals.drop 2).sum
  tips.length = 2 ∧ seam.length = 3 ∧ labels.Nodup ∧ ps.Nodup ∧
  labels.all (· < points.length) = true ∧
  ((coeff.take 2).all (· > 0) && (coeff.drop 2).all (· < 0) ||
    (coeff.take 2).all (· < 0) && (coeff.drop 2).all (· > 0)) = true ∧
  weights.all (· > 0) = true ∧ 0 < m ∧ m = (weights.drop 2).sum ∧
  balanced (moments Prod.fst) ∧ balanced (moments (fun p => p.2.1)) ∧
  balanced (moments (fun p => p.2.2))

def crossing : List Cell → Prop
  | [a,b] => strictRadon (a.filter (fun i => !b.contains i) ++
                           b.filter (fun i => !a.contains i)) (a.filter b.contains)
  | _ => False

private instance (tips seam : Cell) : Decidable (strictRadon tips seam) := by
  unfold strictRadon
  dsimp only
  infer_instance

private instance (pair : List Cell) : Decidable (crossing pair) := by
  cases pair with
  | nil => exact isFalse id
  | cons a t => cases t with
    | nil => exact isFalse id
    | cons b rest => cases rest with
      | nil => unfold crossing; infer_instance
      | cons => exact isFalse id

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem eight_strict_crossings : points.length = 351 ∧ rounds.map List.length = [4,4] ∧
    ∀ r ∈ rounds, ∀ pair ∈ r, crossing pair := by decide +kernel

#print axioms eight_strict_crossings
end ParallelRoundCrossings
