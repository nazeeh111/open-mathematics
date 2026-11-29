import Std

namespace VisibleCut

/-- A pair consists of the crossing labels at the two ends of an edge. -/
abbrev Edge := Nat × Nat

/-- Edges of the Spherogram K11n44 shadow, ordered by the PD strand labels. -/
def edges : List Edge :=
  [(0,1), (1,2), (0,2), (0,3), (3,4), (1,4), (1,2), (2,5),
   (5,6), (6,7), (3,7), (3,4), (4,8), (6,8), (6,9), (9,10),
   (5,10), (5,8), (7,8), (7,9), (9,10), (0,10)]

def crossCount (inside : Nat → Bool) (es : List Edge) : Nat :=
  (es.filter fun e => inside e.1 != inside e.2).length

def mutatedTangle (v : Nat) : Bool := decide (v < 5)

def bandEdges : List Edge :=
  (edges.eraseIdx 18).eraseIdx 4 ++ [(3,11), (4,11), (7,11), (8,11)]

theorem originalCut : crossCount mutatedTangle edges = 4 := by decide

/-- Every placement of the added crossing leaves six edges of the cut. -/
theorem cutAfterBand (side : Bool) :
    crossCount (fun v => if v = 11 then side else mutatedTangle v) bandEdges = 6 := by
  cases side <;> decide

/-- Numerical obstruction to concordance to a (2,±3)-cable. -/
theorem detProductNotSquare (n : Nat) : n*n ≠ 67*3 := by
  intro h
  by_cases hlow : n ≤ 14
  · have b := Nat.mul_le_mul hlow hlow
    omega
  · have hhigh : 15 ≤ n := by omega
    have b := Nat.mul_le_mul hhigh hhigh
    omega

end VisibleCut
