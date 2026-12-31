import Std

/-!
Finite checks for the seventeen positive constructions in Paired Seams.
The geometry of the changes, and the exclusions, are proved separately.
-/
namespace PairedSeams

inductive Vertex where
  | a | b | c | d | p | q | r | s | x
  deriving DecidableEq

open Vertex

abbrev Cell := List Vertex
abbrev Mesh := List Cell

def alphabet := [a,b,c,d,p,q,r,s,x]

def labels (t : Cell) : Cell := alphabet.filter t.contains

def row (m : Mesh) : Mesh := m.map labels

def initial := row [[p,x,a,b],[p,x,b,c],[p,x,c,d],[p,x,d,a],[p,r,a,b],[p,r,b,q],[p,r,q,s],[p,r,s,a]]

abbrev Move := Mesh × Mesh

def strictMoves : List Move := [
  ([[p,x,a,b],[p,r,a,b]], [[p,a,x,r],[p,b,x,r],[a,b,x,r]]),
  ([[p,b,x,r],[p,b,r,q]], [[p,b,q,x],[b,q,r,x],[p,q,r,x]]),
  ([[p,b,q,x],[p,b,c,x]], [[p,b,c,q],[b,c,q,x],[p,c,q,x]])]

def strictWalk := row [[p,a,d,x],[p,c,d,x],[p,c,q,x],[b,c,q,x],[b,q,r,x],[a,b,r,x],[a,p,r,x],[p,q,r,x],[p,q,r,s],[p,a,r,s]]

def flatMoves (aligned : Bool) : List Move :=
  [([[p,x,a,b],[p,x,b,c]], [[p,a,b,c],[p,a,c,x],[a,b,c,x]]),
   (if aligned then ([[p,r,a,b],[p,r,b,q],[p,r,q,s],[p,r,s,a]], [[p,a,b,q],[a,b,q,r],[p,a,q,s],[a,q,r,s]])
    else ([[p,r,a,b],[p,r,b,q]], [[p,a,b,q],[p,r,a,q],[a,b,q,r]])),
   ([[p,a,b,c],[p,a,b,q]], [[p,b,c,q],[p,a,c,q],[a,b,c,q]]),
   ([[a,b,c,q],[a,b,q,r]], [[a,b,c,r],[a,c,q,r],[b,c,q,r]])] ++
  if aligned then [([[p,a,c,q],[a,c,q,r],[p,a,q,s],[a,q,r,s]], [[p,a,r,c],[p,r,q,c],[p,r,q,s],[p,r,s,a]]),
                   ([[x,a,b,c],[r,a,b,c]], [[a,x,r,c],[b,x,r,c]])]
  else []

def flatWalk (aligned : Bool) : Mesh :=
  if aligned then row [[p,x,d,a],[p,x,c,d],[p,a,c,x],[p,a,r,c],[a,x,r,c],[b,x,r,c],[b,c,q,r],[p,r,q,c],[p,r,q,s],[p,r,s,a]]
  else row [[p,x,d,a],[p,x,c,d],[p,a,c,x],[a,b,c,x],[a,b,c,r],[b,c,q,r],[a,c,q,r],[p,a,c,q],[p,r,a,q],[p,r,q,s],[p,r,s,a]]

def bothMoves : List Move :=
  [([[p,x,a,b],[p,x,b,c],[p,x,c,d],[p,x,d,a]], [[p,a,b,c],[p,a,c,d],[a,b,c,x],[a,c,d,x]])] ++
  ((flatMoves true).drop 1).take 4 ++
  [([[p,a,r,c],[p,a,c,d]], [[p,a,r,d],[p,c,d,r],[a,c,d,r]])]

def bothWalk := row [[p,a,r,d],[p,c,d,r],[a,c,d,r],[x,a,c,d],[a,b,c,x],
                     [a,b,c,r],[b,c,q,r],[p,c,q,r],[p,r,q,s],[p,r,s,a]]

def zeroMoves : List Move :=
  (bothMoves.take 3) ++ [([[p,a,c,d],[p,a,c,q]], [[p,d,a,q],[p,c,d,q],[a,c,d,q]])]

def zeroWalk := row [[p,d,a,q],[p,c,d,q],[a,c,d,q],[x,a,c,d],[a,b,c,x],
                     [a,b,c,q],[a,b,q,r],[a,q,r,s],[p,a,q,s]]

def negativeMoves (boundary : Bool) : List Move :=
  bothMoves.take 5 ++
  [([[x,a,b,c],[r,a,b,c]], [[a,x,r,c],[b,x,r,c]]),
   ([[x,a,r,c],[x,a,c,d]], [[r,d,a,c],[r,d,c,x]] ++
    if boundary then [] else [[r,d,a,x]])]

def negativeWalk (boundary : Bool) :=
  row ([[p,a,c,d],[p,a,r,c],[r,d,a,c]] ++
    (if boundary then [] else [[r,d,a,x]]) ++
    [[r,d,c,x],[x,b,r,c],[b,c,q,r],[p,r,q,c],[p,r,q,s],[p,r,s,a]])

def singleInitial := row [[p,x,a,b],[p,x,b,c],[p,x,c,d],[p,x,d,a],[q,p,a,b]]

def singleMoves : List Move :=
  [([[p,x,a,b],[p,x,b,c]], [[p,a,b,c],[p,a,c,x],[a,b,c,x]]),
   ([[p,a,c,x],[p,x,c,d],[p,x,d,a]], [[p,a,c,d],[x,a,c,d]]),
   ([[p,a,b,c],[q,p,a,b]], [[p,b,c,q],[p,a,c,q],[a,b,c,q]]),
   ([[p,a,c,d],[p,a,c,q]], [[p,a,d,q],[p,c,d,q],[a,c,d,q]])]

def singleWalk := row [[p,a,d,q],[p,c,d,q],[a,c,d,q],[a,c,d,x],[a,b,c,x],[a,b,c,q]]

def singleExitMoves (positive : Bool) : List Move :=
  [([[p,x,a,b],[p,x,b,c]], [[p,a,b,c],[p,a,c,x],[a,b,c,x]]),
   ([[p,a,b,c],[q,p,a,b]], [[p,b,c,q],[p,a,c,q],[a,b,c,q]]),
   if positive then ([[p,a,c,q],[p,a,c,x]], [[p,q,a,x],[p,q,c,x],[q,x,a,c]])
   else ([[a,b,c,q],[a,b,c,x]], [[q,x,a,b],[q,x,b,c],[q,x,a,c]])]

def singleExitWalk (positive : Bool) :=
  if positive then row [[p,x,d,a],[p,x,c,d],[p,q,c,x],[p,q,a,x],[q,x,a,c],[a,b,c,x],[a,b,c,q]]
  else row [[p,x,d,a],[p,x,c,d],[p,a,c,x],[p,a,c,q],[q,x,a,c],[q,x,b,c],[q,x,a,b]]

def seamFirst : Move :=
  ([[q,p,a,b],[p,x,a,b]], [[p,q,a,x],[p,q,b,x],[a,b,q,x]])

def shortcutMoves (acrossC : Bool) : List Move :=
  [seamFirst,
   if acrossC then ([[p,x,b,c],[p,x,c,d]], [[p,b,c,d],[x,b,c,d],[p,x,b,d]])
   else ([[p,x,d,a],[a,p,q,x]], [[p,q,a,d],[p,q,d,x],[a,q,d,x]])]

def firstPart (acrossC : Bool) :=
  if acrossC then row [[p,b,c,d],[x,b,c,d],[p,x,b,d],[p,b,q,x]]
  else row [[p,x,b,c],[p,x,c,d],[p,q,d,x],[p,b,q,x]]

def secondPart (acrossC : Bool) :=
  if acrossC then row [[p,x,d,a],[a,p,q,x],[a,b,q,x]]
  else row [[p,q,a,d],[a,q,d,x],[a,b,q,x]]

def thirdMoves : List Move :=
  [seamFirst,
   ([[p,b,q,x],[p,x,b,c]], [[p,b,c,q],[b,c,q,x],[p,c,q,x]]),
   ([[p,c,q,x],[p,x,c,d]], [[p,q,d,x],[p,q,d,c],[q,d,c,x]])]

def thirdWalk := row [[p,x,d,a],[a,p,q,x],[p,q,d,x],[p,q,d,c],[q,d,c,x],[b,c,q,x],[a,b,q,x]]

/-- For the fixed boundary, change the right axial diagonal and flip the seam. -/
def rightThenSeam : List Move := [
  ([[p,r,a,b],[p,r,b,q],[p,r,q,s],[p,r,s,a]], [[p,a,b,q],[a,b,q,r],[p,a,q,s],[a,q,r,s]]),
  ([[p,x,a,b],[p,a,b,q]], [[p,q,a,x],[p,q,b,x],[q,a,b,x]])]

def rightFork (acrossC : Bool) : List Move :=
  rightThenSeam ++ (shortcutMoves acrossC).drop 1

def rightSecond (acrossC : Bool) :=
  secondPart acrossC ++ row [[a,b,q,r],[a,q,r,s],[p,a,q,s]]

def rightTip (aligned : Bool) : List Move :=
  rightThenSeam ++
  [([[p,q,b,x],[p,x,b,c]], [[p,b,c,q],[p,q,c,x],[q,b,c,x]])] ++
  if aligned then [
    ([[p,q,a,x],[p,x,d,a],[p,q,c,x],[p,x,c,d]], [[p,d,a,q],[q,d,a,x],[p,q,d,c],[q,d,c,x]]),
    ([[p,d,a,q],[p,q,d,c]], [[p,a,c,d],[p,a,c,q],[a,c,d,q]])]
  else [([[p,q,c,x],[p,x,c,d]], [[p,q,d,x],[p,q,d,c],[q,d,c,x]])]

def rightWalk (aligned : Bool) :=
  let firstFour := if aligned then [[p,a,c,d],[p,a,c,q],[a,c,d,q],[q,d,a,x]]
                else [[p,x,d,a],[p,q,a,x],[p,q,d,x],[p,q,d,c]]
  row (firstFour ++ [[q,d,c,x],[q,b,c,x],[q,a,b,x],[a,b,q,r],[a,q,r,s],[p,a,q,s]])

def valid (m : Mesh) : Bool :=
  decide m.Nodup && m.all (fun t => t.length == 4)

def run (m : Mesh) : List Move → Option Mesh
  | [] => some m
  | (source, target) :: tail =>
    let old := row source
    let new := row target
    let out := m.filter (fun t => !old.contains t) ++ new
    if valid old && valid out && old.all m.contains &&
        new.all (fun t => !m.contains t) then run out tail
    else none

def owners (m : Mesh) (s : Cell) :=
  m.filter (fun t => (labels s).all t.contains)

def follows (m : Mesh) : Bool :=
  (m.zip m.tail!).all (fun e => (e.1.filter e.2.contains).length == 3)

/-- The two paths partition the cells after the listed changes. Each
    contact has a unique owner at the claimed end. The short path uses
    the single cell pbcq with its two different contact faces. -/
def checked (start : Mesh) (finish : Cell) (moves : List Move) (path : Mesh) : Bool :=
  let short := labels [p,b,c,q]
  let order := short :: path
  match run start moves with
  | none => false
  | some final =>
    valid start && valid final && valid order &&
    order.length == final.length && order.all final.contains &&
    follows path &&
    owners final [p,b,c] == [short] && owners final [p,b,q] == [short] &&
    owners final [p,d,a] == [path.head!] &&
    owners final finish == [path.getLast!]

def paired (start : Mesh) (finish : Cell) (moves : List Move) (left right : Mesh) : Bool :=
  let order := left ++ right
  match run start moves with
  | none => false
  | some final =>
    valid start && valid final && valid order &&
    order.length == final.length && order.all final.contains &&
    follows left && follows right &&
    owners final [p,b,c] == [left.head!] &&
    owners final [p,b,q] == [left.getLast!] &&
    owners final [p,d,a] == [right.head!] &&
    owners final finish == [right.getLast!]

def shortcut (acrossC : Bool) :=
  paired singleInitial [q,a,b] (shortcutMoves acrossC) (firstPart acrossC) (secondPart acrossC)

def twoRows (acrossC : Bool) :=
  paired initial [p,s,a] (rightFork acrossC) (firstPart acrossC) (rightSecond acrossC)

def certified := checked initial [p,s,a]

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem strict_seam : certified strictMoves strictWalk = true := by
  decide +kernel

theorem flat_seam : ∀ b : Bool, certified (flatMoves b) (flatWalk b) = true := by
  decide +kernel

theorem both_aligned : certified bothMoves bothWalk = true := by
  decide +kernel

theorem zero_case : certified zeroMoves zeroWalk = true := by
  decide +kernel

theorem negative_case : ∀ t : Bool, certified (negativeMoves t) (negativeWalk t) = true := by
  decide +kernel

theorem opposing_cell :
    checked singleInitial [q,a,b] singleMoves singleWalk = true := by
  decide +kernel

theorem strict_exits : ∀ t : Bool,
    checked singleInitial [q,a,b] (singleExitMoves t) (singleExitWalk t) = true := by
  decide +kernel

theorem two_moves : ∀ t : Bool, shortcut t = true := by
  decide +kernel

theorem third_move : checked singleInitial [q,a,b] thirdMoves thirdWalk = true := by
  decide +kernel

theorem fixed_pair : ∀ t : Bool, twoRows t = true := by
  decide +kernel

theorem fixed_singleton : ∀ t : Bool, certified (rightTip t) (rightWalk t) = true := by
  decide +kernel

#print axioms fixed_pair
#print axioms fixed_singleton
#print axioms two_moves
#print axioms third_move
#print axioms strict_exits
#print axioms zero_case
#print axioms negative_case
#print axioms both_aligned
#print axioms opposing_cell
#print axioms strict_seam
#print axioms flat_seam

end PairedSeams
