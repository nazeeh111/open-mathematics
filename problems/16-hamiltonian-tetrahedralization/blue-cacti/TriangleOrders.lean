import Std

/-!
# Local certificates for a triangular child

Sites are numbered q=0, h=1, x=2, y=3, r_i=4+i, g_i=9+i, p=12.
Each cell is a list of four distinct sites. The checks concern incidences
and orders of cells. Positivity and the geometry of the two diagonal
alignments are addressed in the paper.
-/

namespace TriangleOrders
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

abbrev Cell := List Nat
abbrev Walk := List Cell

def code (t : Cell) : Nat := t.foldl (fun n a => n + 2^a) 0

def valid (w : Walk) : Bool :=
  (w.all fun c => c.length == 4 && c.eraseDups.length == 4) &&
  (w.map code).eraseDups.length == w.length

def step (c d : Cell) : Bool :=
  (c.filter fun a => d.contains a).length == 3

def route (w : Walk) (s t : Cell) : Bool :=
  s.all (w.headD []).contains && t.all (w.getLast?.getD []).contains &&
  (w.zip w.tail).all (fun ab => step ab.1 ab.2)

def old : Walk :=
  [[1,2,4],[4,5,9],[2,4,5],[12,9,10],[5,9,10],[5,6,10],
   [2,5,6],[2,3,6],[6,7,10],[3,6,7],[12,10,11],[7,10,11],
   [7,8,11],[3,7,8],[1,3,8],[1,2,3]].map (fun c => 0 :: c)

def useOld (ids : List Nat) : Walk := ids.map fun i => old[i]?.getD []

def required (a b : Walk) : Bool :=
  valid (a ++ b) && route a [0,12,9] [0,12,11] && route b [0,9,4] [0,4,1]

def skip (i : Nat) (a b : List Nat) : Bool :=
  let total := i :: (a ++ b)
  total.length == 16 && total.all (fun j => j < 16) &&
  total.eraseDups.length == 16 && required (useOld a) (useOld b)

theorem omitted :
    skip 9 [3,10] [1,4,5,8,11,12,13,14,15,7,6,2,0] = true ∧
    skip 6 [3,4,5,8,9,7,15,14,13,12,11,10] [1,2,0] = true ∧
    skip 2 [3,10] [1,4,5,6,7,9,8,11,12,13,14,15,0] = true ∧
    skip 14 [3,4,5,8,9,13,12,11,10] [1,2,6,7,15,0] = true ∧
    skip 12 [3,4,5,6,7,15,14,13,9,8,11,10] [1,2,0] = true := by
  decide +kernel

def faces (w : Walk) : List Nat :=
  w.flatMap fun t => t.map fun a => code (t.erase a)

def exterior (w : Walk) : List Nat :=
  let sides := faces w
  sides.filter fun f => sides.count f == 1

def sameBoundary (w : Walk) : Bool :=
  let a := exterior w
  let b := exterior old
  let fs := faces w
  a.length == b.length && a.all b.contains && fs.all (fun t => fs.count t ≤ 2)

def rightSide (first : Bool) : Walk :=
  if first then
    [[0,1,6,7]] ++ useOld [8,11,12] ++ [[0,1,7,8],[3,1,7,8],[3,1,6,7],[2,3,1,6]]
  else
    [[0,1,6,8],[0,8,11,6],[0,6,11,10],[7,6,11,10],
     [7,8,11,6],[3,8,6,7],[3,1,6,8],[2,3,1,6]]

def filled (horizontal alignment : Bool) : Walk :=
  let a := if horizontal then [4,1,6] else [5,1,6]
  let b := if horizontal then [4,5,6] else [4,5,1]
  let segment := [0::a] ++ rightSide alignment ++ [2::a,2::b,0::b]
  useOld [1,4,5] ++ (if horizontal then segment.reverse else segment)

theorem aligned (diagonal alignment : Bool) :
    required (useOld [3,10]) (filled diagonal alignment) = true := by
  cases diagonal <;> cases alignment <;> decide +kernel

theorem boundary (diagonal alignment : Bool) :
    sameBoundary (useOld [3,10] ++ filled diagonal alignment) = true := by
  cases diagonal <;> cases alignment <;> decide +kernel

/- A five-sector patch has labels q=0, d=1, i=2, j=3, k=4, l=5, r=6. -/
def wheelOrders : List Walk :=
  let a : Cell := [0,2,3,4]
  let b : Cell := [1,2,3,4]
  let c : Cell := [0,2,4,5]
  let d : Cell := [1,2,4,5]
  let tail : Walk := [[0,1,2,5],[0,1,6,2],[0,1,5,6]]
  let other : Walk := [[0,1,2,4],[0,1,4,5],[0,1,2,5]]
  let endTop : Cell := [0,2,5,6]
  let endLow : Cell := [1,2,5,6]
  [[a,b,d,c] ++ tail, [a,c,d] ++ tail, [a,c] ++ tail,
   [a,b] ++ other ++ [endLow,endTop], [a] ++ other ++ [endLow,endTop],
   [a,b] ++ other ++ [endTop], [a] ++ other ++ [endTop], [a,c,d,endLow,endTop]]

theorem extraGaps :
    wheelOrders.all (fun w =>
        valid w && route w [0,2,3] [0,5,6] && route w [0,3,4] [0,5,6]) = true := by
  decide +kernel

theorem oppositeGap :
    route [[0,2,4,5],[0,2,3,4],[1,2,3,4],[1,2,4,5],[1,2,5,6],[0,2,5,6]]
      [0,4,5] [0,6,2] = true := by
  decide +kernel

end TriangleOrders

#print axioms TriangleOrders.omitted
#print axioms TriangleOrders.aligned
#print axioms TriangleOrders.boundary
#print axioms TriangleOrders.extraGaps
#print axioms TriangleOrders.oppositeGap
