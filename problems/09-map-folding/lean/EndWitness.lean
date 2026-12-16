import GridWindows

/-!
Local checks for the two end tests. The two names L,R represent the
terminals of the low variable region, M,N the high clause region.
A single representative per kind of arc joining regions suffices.
-/

namespace ThreeRows.Ends
open Block

inductive Tag where
 | x | a | f | M | N | h | L | R | g0 | g1 | g2 | g3 | b | y | v | c
 deriving DecidableEq
open Tag

def good : List Tag := [h,L,R,x,g0,y,c,g2,g3,b,g1,a,v,f,M,N]
def bad  : List Tag := [y,x,a,g2,h,L,R,g0,g1,v,f,c,M,N,g3,b]
def flip : List Tag := [x,y,b,a,g2,h,L,R,g0,g1,v,f,c,M,N,g3]

def evenPairs : List (Tag × Tag) :=
  [(x,a),(f,M),(h,N),(g0,g1),(g2,g3),(y,b),(L,v)]
def oddPairs : List (Tag × Tag) :=
  [(a,f),(h,L),(R,g0),(g2,g1),(g3,b),(c,N)]

def clear (w : List Tag) (es : List (Tag × Tag)) :=
  es.all fun e =>
    let u := w.idxOf e.1
    let z := w.idxOf e.2
    let within := fun p => decide (min u z < w.idxOf p ∧ w.idxOf p < max u z)
    es.all fun q => within q.1 == within q.2

def forward (w : List Tag) (es : List (Tag × Tag)) :=
  es.all fun e => decide (w.idxOf e.1 < w.idxOf e.2)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem skeleton :
    (∀ w ∈ [good,bad,flip],
      clear w evenPairs ∧ clear w oddPairs ∧ forward w evenPairs ∧
      forward w [(a,f),(h,L),(R,g0),(g2,g1),(c,N),(a,v),(c,g3),(x,b),(y,a)]) ∧
    forward good [(x,y),(g3,b)] ∧ forward bad [(y,x),(g3,b),(v,c)] ∧
    forward flip [(x,y),(b,g3),(v,c)] := by decide +kernel

/-- These are the only four ranks needed to force the two thresholds
into the required order. -/
theorem force {p q u z : Nat}
    (xy : p < q) (ya : q < u) (ne : u ≠ z)
    (separate : ¬ (p < q ∧ q < u ∧ u < z)) : z < u := by omega

/-- Pass 0 represents any ordinary stamp. Passes 1 and 2 are the two
special stamps at the very end of the reversed order. -/
def keep (cut : Nat) : List (Nat × Nat) :=
  jointWord.flatMap fun k =>
    let z := k % 42
    let a := z/14
    let c := z%14
    let ids := if k < 42 then (List.range 3).take cut else (List.range 3).drop cut
    let ordered := if (a+c+1)%2 = 0 then ids else ids.reverse
    ordered.filterMap fun i =>
      if i = 0 ∨ c = 0 ∨ 9 ≤ c then some (i,z) else none

def differences (a b : List Nat) :=
  (a.zip b).zipIdx.filterMap fun ((u,z),i) =>
    if u = z then none else some (i,u ^^^ z)

theorem agreement :
    keep 1 = keep 3 ∧ (keep 1).length = 78 ∧
    differences X.east Y.east = [(1,6),(3,7),(4,7),(5,1),(6,7)] ∧
    differences X.south Y.south = [(2,1),(3,1),(4,1),(5,1)] := by
  decide +kernel

end ThreeRows.Ends
