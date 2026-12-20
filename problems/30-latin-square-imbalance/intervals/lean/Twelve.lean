import Delay
import Mathlib.Tactic.IntervalCases

/-!
# The four intervals of shifts

We form the forward map from the twelve ranks and the block offsets.
The coefficient lists for a right inverse are data. Kernel reduction
checks their products with the forward map, their size and their
delay bound. No determinant or polynomial library is needed.
-/
namespace Balance.Twelve
open Delay

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def seed (j : ℕ) : ℕ :=
  [0, 5, 8, 2, 10, 4, 7, 1, 9, 3, 6, 11][j % 12]?.getD 0

def offsets : ℕ → List ℤ
  | 0 | 1 => [0,0,0,0,0,0]
  | 2 => [0,0,0,0,0,1]
  | 3 => [1,0,0,-1,0,1]
  | 4 | 5 => [0,0,1,0,1,0]
  | 6 => [0,0,1,0,1,1]
  | 7 => [0,0,1,1,0,1]
  | 8 | 9 => [1,1,0,1,0,1]
  | 10 => [1,1,1,1,1,0]
  | _ => [0,0,2,1,1,1]

def start (r j : ℕ) : ℤ :=
  ((offsets r ++ (offsets r).reverse).take j).sum

def below (i j : ℕ) : ℤ := if seed i < seed j then 1 else 0

def contribution (r t j : ℕ) : Row :=
  let u := below (12+j-t-1) j - below (12+j-t) j
  let v := below (j+t+1) j - below (j+t) j
  let b := if j < t then start r (12+j-t) - r else start r (j-t)
  let f := start r j - b + if j = t ∧ seed j ≥ 6 then ((r%2:ℕ) : ℤ) else 0
  let g := start r (j+t+1) - start r j
  (if u = 0 then [] else [(⟨j-2,false,f⟩,u)]) ++
  (if v = 0 then [] else [(⟨j-2,true,g⟩,v)])

/-- Input index 0 through 3 means block 2 through 5.
    Output index 0 through 3 means block distance 2 through 5. -/
def forward (r i : ℕ) : Row :=
  [2,3,4,5].flatMap (contribution r (i+2))

/-- The first four rows of each inverse, with the reflected inputs attached. -/
def backward : ℕ → ℕ → Row
  | 0, 0 =>
    [(⟨1,false,0⟩,1), (⟨0,true,0⟩,1), (⟨1,true,0⟩,2), (⟨2,true,0⟩,1),
     (⟨3,true,0⟩,1)]
  | 0, 1 =>
    [(⟨0,false,0⟩,-1), (⟨1,false,0⟩,-3), (⟨2,false,0⟩,-2), (⟨3,false,0⟩,-2),
     (⟨1,true,0⟩,-1)]
  | 0, 2 =>
    [(⟨0,false,0⟩,1), (⟨1,false,0⟩,3), (⟨2,false,0⟩,2), (⟨3,false,0⟩,3),
     (⟨1,true,0⟩,1), (⟨2,true,0⟩,-1), (⟨3,true,0⟩,-1)]
  | 0, 3 =>
    [(⟨2,false,0⟩,1), (⟨3,false,0⟩,1), (⟨0,true,0⟩,-1), (⟨1,true,0⟩,-2),
     (⟨2,true,0⟩,-2), (⟨3,true,0⟩,-2)]
  | 1, 0 =>
    [(⟨1,false,-1⟩,1), (⟨0,true,-1⟩,1), (⟨1,true,-1⟩,2), (⟨2,true,-1⟩,1),
     (⟨3,true,-1⟩,1)]
  | 1, 1 =>
    [(⟨0,false,1⟩,-1), (⟨1,false,0⟩,-1), (⟨1,false,1⟩,-2), (⟨2,false,0⟩,-1),
     (⟨2,false,1⟩,-1), (⟨3,false,0⟩,-1), (⟨3,false,1⟩,-1), (⟨1,true,1⟩,-1)]
  | 1, 2 =>
    [(⟨0,false,-1⟩,-1), (⟨0,false,0⟩,2), (⟨1,false,-2⟩,-1), (⟨1,false,0⟩,4),
     (⟨2,false,0⟩,2), (⟨3,false,-1⟩,1), (⟨3,false,0⟩,2), (⟨0,true,-2⟩,-1),
     (⟨0,true,-1⟩,1), (⟨1,true,-2⟩,-2), (⟨1,true,-1⟩,1), (⟨1,true,0⟩,2),
     (⟨2,true,-2⟩,-1), (⟨3,true,-2⟩,-1)]
  | 1, 3 =>
    [(⟨0,false,0⟩,-1), (⟨0,false,1⟩,1), (⟨1,false,-1⟩,-1), (⟨1,false,0⟩,-1),
     (⟨1,false,1⟩,2), (⟨2,false,1⟩,1), (⟨3,false,1⟩,1), (⟨0,true,-1⟩,-1),
     (⟨1,true,-1⟩,-2), (⟨1,true,0⟩,-1), (⟨1,true,1⟩,1), (⟨2,true,-1⟩,-1),
     (⟨2,true,0⟩,-1), (⟨3,true,-1⟩,-1), (⟨3,true,0⟩,-1)]
  | 2, 0 =>
    [(⟨1,false,-2⟩,1), (⟨0,true,0⟩,1), (⟨1,true,0⟩,2), (⟨2,true,0⟩,1),
     (⟨3,true,0⟩,1)]
  | 2, 1 =>
    [(⟨0,false,2⟩,-1), (⟨1,false,0⟩,-1), (⟨1,false,2⟩,-2), (⟨2,false,0⟩,-1),
     (⟨2,false,2⟩,-1), (⟨3,false,0⟩,-1), (⟨3,false,2⟩,-1), (⟨1,true,4⟩,-1)]
  | 2, 2 =>
    [(⟨0,false,2⟩,1), (⟨1,false,0⟩,1), (⟨1,false,2⟩,2), (⟨2,false,0⟩,1),
     (⟨2,false,2⟩,1), (⟨3,false,0⟩,2), (⟨3,false,2⟩,1), (⟨1,true,4⟩,1),
     (⟨2,true,2⟩,-1), (⟨3,true,2⟩,-1)]
  | 2, 3 =>
    [(⟨1,false,-2⟩,-1), (⟨1,false,0⟩,1), (⟨2,false,0⟩,1), (⟨3,false,0⟩,1),
     (⟨0,true,0⟩,-1), (⟨1,true,0⟩,-2), (⟨2,true,0⟩,-1), (⟨2,true,2⟩,-1),
     (⟨3,true,0⟩,-1), (⟨3,true,2⟩,-1)]
  | 3, 0 =>
    [(⟨1,false,-3⟩,1), (⟨2,false,-3⟩,1), (⟨2,false,0⟩,-1), (⟨3,false,-4⟩,1),
     (⟨3,false,-1⟩,-1), (⟨0,true,0⟩,1), (⟨1,true,1⟩,1), (⟨1,true,2⟩,1),
     (⟨2,true,-1⟩,-1), (⟨2,true,1⟩,1), (⟨2,true,2⟩,1), (⟨3,true,0⟩,-1),
     (⟨3,true,2⟩,1), (⟨3,true,3⟩,1)]
  | 3, 1 =>
    [(⟨0,false,-1⟩,-1), (⟨1,false,-3⟩,-1), (⟨1,false,-2⟩,-2), (⟨2,false,-3⟩,-1),
     (⟨2,false,-2⟩,-2), (⟨2,false,0⟩,1), (⟨2,false,1⟩,1), (⟨2,false,2⟩,-1),
     (⟨3,false,-4⟩,-1), (⟨3,false,-3⟩,-2), (⟨3,false,-1⟩,1), (⟨3,false,0⟩,1),
     (⟨3,false,1⟩,-1), (⟨0,true,1⟩,-1), (⟨0,true,2⟩,1), (⟨1,true,2⟩,-2),
     (⟨1,true,4⟩,1), (⟨2,true,-1⟩,1), (⟨2,true,0⟩,1), (⟨2,true,1⟩,-1),
     (⟨2,true,2⟩,-2), (⟨2,true,4⟩,1), (⟨3,true,0⟩,1), (⟨3,true,1⟩,1),
     (⟨3,true,2⟩,-1), (⟨3,true,3⟩,-2), (⟨3,true,5⟩,1)]
  | 3, 2 =>
    [(⟨0,false,-1⟩,1), (⟨1,false,-3⟩,1), (⟨1,false,-2⟩,2), (⟨2,false,-3⟩,1),
     (⟨2,false,-2⟩,2), (⟨2,false,1⟩,-1), (⟨3,false,-4⟩,1), (⟨3,false,-3⟩,2),
     (⟨3,false,-2⟩,1), (⟨3,false,0⟩,-1), (⟨0,true,0⟩,-1), (⟨0,true,1⟩,1),
     (⟨1,true,1⟩,-1), (⟨1,true,2⟩,1), (⟨1,true,3⟩,1), (⟨2,true,-1⟩,-1),
     (⟨2,true,0⟩,-1), (⟨2,true,1⟩,-1), (⟨2,true,2⟩,1), (⟨2,true,3⟩,1),
     (⟨3,true,0⟩,-1), (⟨3,true,1⟩,-1), (⟨3,true,2⟩,-1), (⟨3,true,3⟩,1),
     (⟨3,true,4⟩,1)]
  | 3, 3 =>
    [(⟨2,false,2⟩,1), (⟨3,false,1⟩,1), (⟨0,true,2⟩,-1), (⟨1,true,3⟩,-1),
     (⟨1,true,4⟩,-1), (⟨2,true,3⟩,-1), (⟨2,true,4⟩,-1), (⟨3,true,4⟩,-1),
     (⟨3,true,5⟩,-1)]
  | 4, 0 =>
    [(⟨1,false,0⟩,1), (⟨0,true,2⟩,1), (⟨1,true,2⟩,2), (⟨2,true,3⟩,1),
     (⟨3,true,3⟩,1)]
  | 4, 1 =>
    [(⟨0,false,-1⟩,-1), (⟨1,false,-1⟩,-3), (⟨2,false,-2⟩,-2), (⟨3,false,-2⟩,-2),
     (⟨1,true,1⟩,-1)]
  | 4, 2 =>
    [(⟨0,false,0⟩,1), (⟨1,false,0⟩,3), (⟨2,false,-1⟩,2), (⟨3,false,-1⟩,3),
     (⟨1,true,2⟩,1), (⟨2,true,3⟩,-1), (⟨3,true,3⟩,-1)]
  | 4, 3 =>
    [(⟨2,false,-2⟩,1), (⟨3,false,-2⟩,1), (⟨0,true,1⟩,-1), (⟨1,true,1⟩,-2),
     (⟨2,true,2⟩,-2), (⟨3,true,2⟩,-2)]
  | 5, 0 =>
    [(⟨1,false,-1⟩,1), (⟨0,true,1⟩,1), (⟨1,true,1⟩,2), (⟨2,true,2⟩,1),
     (⟨3,true,2⟩,1)]
  | 5, 1 =>
    [(⟨0,false,0⟩,-1), (⟨1,false,-1⟩,-1), (⟨1,false,0⟩,-2), (⟨2,false,-2⟩,-1),
     (⟨2,false,-1⟩,-1), (⟨3,false,-2⟩,-1), (⟨3,false,-1⟩,-1), (⟨1,true,2⟩,-1)]
  | 5, 2 =>
    [(⟨0,false,-1⟩,-1), (⟨0,false,0⟩,2), (⟨1,false,-2⟩,-1), (⟨1,false,0⟩,4),
     (⟨2,false,-1⟩,2), (⟨3,false,-2⟩,1), (⟨3,false,-1⟩,2), (⟨0,true,0⟩,-1),
     (⟨0,true,1⟩,1), (⟨1,true,0⟩,-2), (⟨1,true,1⟩,1), (⟨1,true,2⟩,2),
     (⟨2,true,1⟩,-1), (⟨3,true,1⟩,-1)]
  | 5, 3 =>
    [(⟨0,false,-1⟩,-1), (⟨0,false,0⟩,1), (⟨1,false,-2⟩,-1), (⟨1,false,-1⟩,-1),
     (⟨1,false,0⟩,2), (⟨2,false,-1⟩,1), (⟨3,false,-1⟩,1), (⟨0,true,0⟩,-1),
     (⟨1,true,0⟩,-2), (⟨1,true,1⟩,-1), (⟨1,true,2⟩,1), (⟨2,true,1⟩,-1),
     (⟨2,true,2⟩,-1), (⟨3,true,1⟩,-1), (⟨3,true,2⟩,-1)]
  | 6, 0 =>
    [(⟨1,false,-2⟩,1), (⟨0,true,2⟩,1), (⟨1,true,2⟩,2), (⟨2,true,3⟩,1),
     (⟨3,true,3⟩,1)]
  | 6, 1 =>
    [(⟨0,false,1⟩,-1), (⟨1,false,-1⟩,-1), (⟨1,false,1⟩,-2), (⟨2,false,-2⟩,-1),
     (⟨2,false,0⟩,-1), (⟨3,false,-2⟩,-1), (⟨3,false,0⟩,-1), (⟨1,true,5⟩,-1)]
  | 6, 2 =>
    [(⟨0,false,2⟩,1), (⟨1,false,0⟩,1), (⟨1,false,2⟩,2), (⟨2,false,-1⟩,1),
     (⟨2,false,1⟩,1), (⟨3,false,-1⟩,2), (⟨3,false,1⟩,1), (⟨1,true,6⟩,1),
     (⟨2,true,5⟩,-1), (⟨3,true,5⟩,-1)]
  | 6, 3 =>
    [(⟨1,false,-3⟩,-1), (⟨1,false,-1⟩,1), (⟨2,false,-2⟩,1), (⟨3,false,-2⟩,1),
     (⟨0,true,1⟩,-1), (⟨1,true,1⟩,-2), (⟨2,true,2⟩,-1), (⟨2,true,4⟩,-1),
     (⟨3,true,2⟩,-1), (⟨3,true,4⟩,-1)]
  | 7, 0 =>
    [(⟨0,false,-2⟩,1), (⟨0,false,-1⟩,-1), (⟨1,false,-3⟩,2), (⟨1,false,-1⟩,-1),
     (⟨2,false,-3⟩,1), (⟨2,false,-2⟩,-1), (⟨3,false,-3⟩,1), (⟨3,false,-2⟩,-1),
     (⟨0,true,1⟩,1), (⟨1,true,1⟩,2), (⟨1,true,2⟩,1), (⟨1,true,3⟩,-1),
     (⟨2,true,2⟩,2), (⟨2,true,3⟩,-1), (⟨3,true,2⟩,2), (⟨3,true,3⟩,-1)]
  | 7, 1 =>
    [(⟨0,false,-2⟩,1), (⟨0,false,-1⟩,-1), (⟨0,false,0⟩,-1), (⟨1,false,-3⟩,2),
     (⟨1,false,-1⟩,-3), (⟨1,false,0⟩,-2), (⟨2,false,-3⟩,1), (⟨2,false,-2⟩,-1),
     (⟨2,false,-1⟩,-2), (⟨3,false,-3⟩,1), (⟨3,false,-2⟩,-1), (⟨3,false,-1⟩,-2),
     (⟨0,true,1⟩,1), (⟨0,true,3⟩,-1), (⟨1,true,1⟩,2), (⟨1,true,2⟩,1),
     (⟨1,true,3⟩,-2), (⟨1,true,4⟩,-2), (⟨2,true,2⟩,2), (⟨2,true,3⟩,-1),
     (⟨2,true,4⟩,-1), (⟨3,true,2⟩,2), (⟨3,true,3⟩,-1), (⟨3,true,4⟩,-1)]
  | 7, 2 =>
    [(⟨0,false,-2⟩,-1), (⟨0,false,-1⟩,1), (⟨0,false,0⟩,1), (⟨1,false,-3⟩,-2),
     (⟨1,false,-1⟩,3), (⟨1,false,0⟩,2), (⟨2,false,-3⟩,-1), (⟨2,false,-2⟩,1),
     (⟨2,false,-1⟩,2), (⟨3,false,-2⟩,1), (⟨3,false,-1⟩,2), (⟨0,true,1⟩,-1),
     (⟨0,true,3⟩,1), (⟨1,true,1⟩,-2), (⟨1,true,2⟩,-1), (⟨1,true,3⟩,2),
     (⟨1,true,4⟩,2), (⟨2,true,2⟩,-2), (⟨2,true,4⟩,1), (⟨3,true,2⟩,-2),
     (⟨3,true,4⟩,1)]
  | 7, 3 =>
    [(⟨0,false,-2⟩,-1), (⟨0,false,0⟩,1), (⟨1,false,-3⟩,-2), (⟨1,false,-2⟩,-2),
     (⟨1,false,-1⟩,2), (⟨1,false,0⟩,2), (⟨2,false,-3⟩,-1), (⟨2,false,-1⟩,2),
     (⟨3,false,-3⟩,-1), (⟨3,false,-1⟩,2), (⟨0,true,1⟩,-1), (⟨0,true,2⟩,-1),
     (⟨0,true,3⟩,1), (⟨1,true,1⟩,-2), (⟨1,true,2⟩,-3), (⟨1,true,3⟩,1),
     (⟨1,true,4⟩,2), (⟨2,true,2⟩,-2), (⟨2,true,3⟩,-1), (⟨2,true,4⟩,1),
     (⟨3,true,2⟩,-2), (⟨3,true,3⟩,-1), (⟨3,true,4⟩,1)]
  | 8, 0 =>
    [(⟨1,false,-3⟩,1), (⟨0,true,1⟩,1), (⟨1,true,2⟩,2), (⟨2,true,2⟩,1),
     (⟨3,true,3⟩,1)]
  | 8, 1 =>
    [(⟨0,false,-1⟩,-1), (⟨1,false,-2⟩,-3), (⟨2,false,-2⟩,-2), (⟨3,false,-3⟩,-2),
     (⟨1,true,3⟩,-1)]
  | 8, 2 =>
    [(⟨0,false,-2⟩,1), (⟨1,false,-3⟩,3), (⟨2,false,-3⟩,2), (⟨3,false,-4⟩,3),
     (⟨1,true,2⟩,1), (⟨2,true,2⟩,-1), (⟨3,true,3⟩,-1)]
  | 8, 3 =>
    [(⟨2,false,-2⟩,1), (⟨3,false,-3⟩,1), (⟨0,true,2⟩,-1), (⟨1,true,3⟩,-2),
     (⟨2,true,3⟩,-2), (⟨3,true,4⟩,-2)]
  | 9, 0 =>
    [(⟨1,false,-4⟩,1), (⟨0,true,0⟩,1), (⟨1,true,1⟩,2), (⟨2,true,1⟩,1),
     (⟨3,true,2⟩,1)]
  | 9, 1 =>
    [(⟨0,false,0⟩,-1), (⟨1,false,-2⟩,-1), (⟨1,false,-1⟩,-2), (⟨2,false,-2⟩,-1),
     (⟨2,false,-1⟩,-1), (⟨3,false,-3⟩,-1), (⟨3,false,-2⟩,-1), (⟨1,true,4⟩,-1)]
  | 9, 2 =>
    [(⟨0,false,-3⟩,-1), (⟨0,false,-2⟩,2), (⟨1,false,-5⟩,-1), (⟨1,false,-3⟩,4),
     (⟨2,false,-3⟩,2), (⟨3,false,-5⟩,1), (⟨3,false,-4⟩,2), (⟨0,true,-1⟩,-1),
     (⟨0,true,0⟩,1), (⟨1,true,0⟩,-2), (⟨1,true,1⟩,1), (⟨1,true,2⟩,2),
     (⟨2,true,0⟩,-1), (⟨3,true,1⟩,-1)]
  | 9, 3 =>
    [(⟨0,false,-1⟩,-1), (⟨0,false,0⟩,1), (⟨1,false,-3⟩,-1), (⟨1,false,-2⟩,-1),
     (⟨1,false,-1⟩,2), (⟨2,false,-1⟩,1), (⟨3,false,-2⟩,1), (⟨0,true,1⟩,-1),
     (⟨1,true,2⟩,-2), (⟨1,true,3⟩,-1), (⟨1,true,4⟩,1), (⟨2,true,2⟩,-1),
     (⟨2,true,3⟩,-1), (⟨3,true,3⟩,-1), (⟨3,true,4⟩,-1)]
  | 10, 0 =>
    [(⟨1,false,-1⟩,1), (⟨0,true,3⟩,1), (⟨1,true,4⟩,2), (⟨2,true,5⟩,1),
     (⟨3,true,6⟩,1)]
  | 10, 1 =>
    [(⟨0,false,-4⟩,-1), (⟨1,false,-5⟩,-2), (⟨1,false,-3⟩,-1), (⟨2,false,-6⟩,-1),
     (⟨2,false,-4⟩,-1), (⟨3,false,-7⟩,-1), (⟨3,false,-5⟩,-1), (⟨1,true,0⟩,-1)]
  | 10, 2 =>
    [(⟨0,false,-4⟩,1), (⟨1,false,-5⟩,2), (⟨1,false,-3⟩,1), (⟨2,false,-6⟩,1),
     (⟨2,false,-4⟩,1), (⟨3,false,-7⟩,1), (⟨3,false,-5⟩,2), (⟨1,true,0⟩,1),
     (⟨2,true,3⟩,-1), (⟨3,true,4⟩,-1)]
  | 10, 3 =>
    [(⟨1,false,-3⟩,1), (⟨1,false,-1⟩,-1), (⟨2,false,-4⟩,1), (⟨3,false,-5⟩,1),
     (⟨0,true,3⟩,-1), (⟨1,true,4⟩,-2), (⟨2,true,3⟩,-1), (⟨2,true,5⟩,-1),
     (⟨3,true,4⟩,-1), (⟨3,true,6⟩,-1)]
  | 11, 0 =>
    [(⟨0,false,-2⟩,1), (⟨0,false,-1⟩,-1), (⟨1,false,-3⟩,2), (⟨1,false,-1⟩,-1),
     (⟨2,false,-4⟩,1), (⟨2,false,-3⟩,-1), (⟨3,false,-4⟩,1), (⟨3,false,-3⟩,-1),
     (⟨0,true,3⟩,1), (⟨1,true,3⟩,2), (⟨1,true,4⟩,1), (⟨1,true,5⟩,-1),
     (⟨2,true,5⟩,2), (⟨2,true,6⟩,-1), (⟨3,true,5⟩,2), (⟨3,true,6⟩,-1)]
  | 11, 1 =>
    [(⟨0,false,-3⟩,1), (⟨0,false,-2⟩,-1), (⟨0,false,-1⟩,-1), (⟨1,false,-4⟩,2),
     (⟨1,false,-2⟩,-3), (⟨1,false,-1⟩,-2), (⟨2,false,-5⟩,1), (⟨2,false,-4⟩,-1),
     (⟨2,false,-3⟩,-2), (⟨3,false,-5⟩,1), (⟨3,false,-4⟩,-1), (⟨3,false,-3⟩,-2),
     (⟨0,true,2⟩,1), (⟨0,true,4⟩,-1), (⟨1,true,2⟩,2), (⟨1,true,3⟩,1),
     (⟨1,true,4⟩,-2), (⟨1,true,5⟩,-2), (⟨2,true,4⟩,2), (⟨2,true,5⟩,-1),
     (⟨2,true,6⟩,-1), (⟨3,true,4⟩,2), (⟨3,true,5⟩,-1), (⟨3,true,6⟩,-1)]
  | 11, 2 =>
    [(⟨0,false,-2⟩,-1), (⟨0,false,-1⟩,1), (⟨0,false,0⟩,1), (⟨1,false,-3⟩,-2),
     (⟨1,false,-1⟩,3), (⟨1,false,0⟩,2), (⟨2,false,-4⟩,-1), (⟨2,false,-3⟩,1),
     (⟨2,false,-2⟩,2), (⟨3,false,-3⟩,1), (⟨3,false,-2⟩,2), (⟨0,true,3⟩,-1),
     (⟨0,true,5⟩,1), (⟨1,true,3⟩,-2), (⟨1,true,4⟩,-1), (⟨1,true,5⟩,2),
     (⟨1,true,6⟩,2), (⟨2,true,5⟩,-2), (⟨2,true,7⟩,1), (⟨3,true,5⟩,-2),
     (⟨3,true,7⟩,1)]
  | 11, 3 =>
    [(⟨0,false,-3⟩,-1), (⟨0,false,-1⟩,1), (⟨1,false,-4⟩,-2), (⟨1,false,-3⟩,-2),
     (⟨1,false,-2⟩,2), (⟨1,false,-1⟩,2), (⟨2,false,-5⟩,-1), (⟨2,false,-3⟩,2),
     (⟨3,false,-5⟩,-1), (⟨3,false,-3⟩,2), (⟨0,true,2⟩,-1), (⟨0,true,3⟩,-1),
     (⟨0,true,4⟩,1), (⟨1,true,2⟩,-2), (⟨1,true,3⟩,-3), (⟨1,true,4⟩,1),
     (⟨1,true,5⟩,2), (⟨2,true,4⟩,-2), (⟨2,true,5⟩,-1), (⟨2,true,6⟩,1),
     (⟨3,true,4⟩,-2), (⟨3,true,5⟩,-1), (⟨3,true,6⟩,1)]
  | _, _ => []
def checkRow (r i : ℕ) : Bool :=
  decide (reduce (comp (backward r) (forward r i)) = [(⟨i,false,0⟩,1)] ∧
    mass (backward r i) ≤ 35 ∧ localRow (backward r i) = true)

def check (r : ℕ) := (List.range 4).all (checkRow r)

private theorem products (r : ℕ) (hr : r < 12) : check r = true := by
  interval_cases r <;> decide +kernel

theorem certificate (r i : ℕ) (hr : r < 12) (hi : i < 4) :
    reduce (comp (backward r) (forward r i)) = [(⟨i,false,0⟩,1)] ∧
    mass (backward r i) ≤ 35 ∧ localRow (backward r i) = true := by
  have h := products r hr
  unfold check at h
  have e := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  exact of_decide_eq_true e

/-- Right inverse over integral signals. -/
theorem right_inverse (r : ℕ) (hr : r < 12) (w : ℤ) (y : Signals)
    (i : ℕ) (hi : i < 4) (x : ℤ) :
    applyRows w (forward r) (applyRows w (backward r) y) i x = y i x := by
  change eval w (applyRows w (backward r) y) x (forward r i) = _
  rw [eval_comp, ← eval_reduce, (certificate r i hr hi).1]
  simp [eval,time]

/-- A bounded target on the interior has integral corrections with a
bounded primitive supported on a slightly larger interval. -/
theorem variations (r : ℕ) (hr : r < 12) (w H B : ℤ) (hB : 0 ≤ B) (y : Signals)
    (hsize : ∀ i x, |y i x| ≤ B) (hvan : vanishes w H y) :
    ∃ z p : Signals, ∀ i, i < 4 → ∀ x,
      applyRows w (forward r) z i x = diff y i x ∧
      z i x = p i (x+1) - p i x ∧ |z i x| ≤ 70*B ∧
      (x < H-7 ∨ w-H+7 < x → p i x = 0) ∧
      (x < H-8 ∨ w-H+8 < x → z i x = 0) := by
  refine ⟨applyRows w (backward r) (diff y),
    fun i x => prim w y x (backward r i), ?_⟩
  intro i hi x
  obtain ⟨_, hm, hl⟩ := certificate r i hr hi
  have hd (j t) : |diff y j t| ≤ 2*B := by
    have h₀ := abs_le.mp (hsize j t)
    have h₁ := abs_le.mp (hsize j (t+1))
    rw [diff, abs_le]
    omega
  refine ⟨right_inverse r hr w _ i hi x, eval_diff w x _ _, ?_,
    prim_local w H x y hvan _ hl, ?_⟩
  · exact (size w x (2*B) _ hd _).trans (by
      calc
        mass (backward r i) * (2*B) ≤ 35*(2*B) :=
          mul_le_mul_of_nonneg_right hm (by omega)
        _ = 70*B := by ring)
  · intro hx
    change eval w (diff y) x (backward r i) = _
    rw [eval_diff, prim_local w H (x+1) y hvan _ hl (by omega),
      prim_local w H x y hvan _ hl (by omega), sub_zero]

/-- The constant level matrix acts on four independent integral variables. -/
theorem levels (a b c d : ℤ) :
    ∃ x y z t : ℤ, x-2*y+z = a ∧ y-2*z = b ∧ z-t = c ∧ t = d := by
  exact ⟨a+2*b+3*(c+d), b+2*(c+d), c+d, d,
    by ring, by ring, by ring, rfl⟩

end Balance.Twelve
