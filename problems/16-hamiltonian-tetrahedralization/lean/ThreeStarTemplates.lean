import Lean
/-!
Closed checks of the sixteen rows in the Appendix. A plus or minus
is the determinant sign in the printed letter order. Each row is checked
against the original ten cells, with each incidence counted once.
The same vertex numbering is used in ThreeStarCensus.
-/
open Lean
namespace ThreeStarTemplates
set_option maxHeartbeats 0
set_option maxRecDepth 50000
abbrev Cell := List Nat
abbrev Signed := Cell × Bool
abbrev Visit := List Signed
abbrev Row := List Visit

def labels := "pabcAXBYCZ".toList
private def readWord (s : String) : IO Signed := do
  let sign :: l := s.toList | throw (IO.userError "missing word")
  unless sign == '+' || sign == '-' do throw (IO.userError "bad sign")
  return (l.map labels.idxOf,sign == '+')

private def parse : IO (List Row) := do
  let file ← IO.FS.readFile "../punctures/visits.txt"
  let mut result := []
  for line in file.splitOn "\n" do
    if line.isEmpty then continue
    let [idx,body] := line.splitOn "  " | throw (IO.userError "missing label")
    unless idx.toNat? == some (result.length+1) do throw (IO.userError "bad label")
    let row ← (body.splitOn " / ").mapM fun v => (v.splitOn " ").mapM readWord
    result := row :: result
  return result.reverse

elab "readThreeStars%" : term => do
  pure (toExpr (← parse))

def data : List Row := readThreeStars%
def initial : Visit :=
  [[1,2,3],[2,1,5],[1,4,5],[1,9,4],[3,2,7],[2,6,7],[2,5,6],
   [1,3,9],[3,8,9],[3,7,8]].map (fun f => (f++[0],true))
def even : Cell → Bool
  | [] => true
  | x :: l => (((l.filter (· < x)).length % 2 == 0) == even l)
def label (l : Cell) := (l.map fun x => 2^x).sum

def insertNat (x : Nat) : Cell → Cell
  | [] => [x]
  | y::l => if x ≤ y then x::y::l else y::insertNat x l

def sorted (xs : Cell) := xs.foldr insertNat []

def incidences (v : Signed) :=
  let (q,s) := v
  let pos := even q == s
  let r := sorted q
  (List.range 4).map fun i =>
    label (r.erase r[i]!) + if ((i%2 == 1) == pos) then 1024 else 0

def boundary (l : List Nat) :=
  sorted (l.filter fun a => !l.contains (a ^^^ 1024))

def touch (x y : Nat) :=
  let i := x &&& y
  let j := i &&& (i-1)
  let k := j &&& (j-1)
  k != 0 && (k &&& (k-1)) == 0

def port (i : Nat) := label [0,4+i,4+(i+1)%6]
def path (v : Visit) (a b : Nat) :=
  let seq := v.map (fun c => label c.1)
  !seq.isEmpty && (seq.zipWith touch seq.tail).all id &&
    touch (port a) (seq.headD 0) && touch (port b) (seq.getLastD 0)

def requests (r : Row) :=
  match r with
  | [x] => path x 0 5
  | [x,y] => path x 0 1 && path y 2 5
  | [x,y,z] => path x 0 1 && path y 2 3 && path z 4 5
  | _ => false

def test (i : Nat) (r : Row) :=
  let cs := r.flatten
  let names := cs.map fun t => label t.1
  let slots := cs.flatMap incidences
  let n := if i ≤ 4 then 3 else if i ≤ 11 then 2 else 1
  r.length == n && cs.length ≤ 11+n &&
    (cs.all fun t => t.1.length == 4 && t.1.eraseDups == t.1 && t.1.all (· < 10)) &&
    names.eraseDups == names && slots.eraseDups == slots &&
    boundary slots == boundary (initial.flatMap incidences) &&
    requests r &&
    (i > 2 || requests [r[0]!,r[1]! ++ r[2]!]) &&
    (![1,5,6,7,9].contains i || requests [cs])

theorem visits : data.length = 16 ∧
    ((List.range 16).all fun i => test (i+1) data[i]!) := by decide +kernel

/-- A five-sector site has room for at most two consecutive charges.
The arguments record charges on ab, ac, aX, aZ at a, in that order.
(The spoke aA is omitted.) -/
def allowed (u v x z : Bool) := !(u && z || v && x || x && z)

theorem charges {ab bc ca ax bx by' cy cz az : Bool}
    (ha : allowed ab (!ca) ax az)
    (hb : allowed bc (!ab) by' bx)
    (hc : allowed ca (!bc) cz cy)
    (hx : ax || bx) (hy : by' || cy) (hz : cz || az) :
    (ab && bc && ca && ax && by' && cz) ∨
    (!ab && !bc && !ca && bx && cy && az) := by
  revert ab bc ca ax bx by' cy cz az
  decide +kernel

#print axioms charges
#print axioms visits
end ThreeStarTemplates
