import Higher
import PencilWeights

namespace AJTPencil
open AJTHigher
set_option maxRecDepth 180000
set_option maxHeartbeats 400000000

abbrev Price := Nat × Nat × Int

def bin2 (k : Nat) : Int := Int.ofNat (k * (k-1) / 2)
def cap (g : Nat) : Nat :=
  (List.range (2*g-15)).reverse.foldl (fun x j => x*(36-j)/(g-j)) 1

theorem pointCaps : (List.range 4).map (fun i => cap (i+9)) =
    [68,1357,25131,421260] := by rfl

def price (Q : List Price) (g : Nat) : Int :=
  (Q.map fun (a,k,c) => if g == a then (k:Int)*c else 0).sum

-- Use both orientations of the transform, doubling diagonal entries.
def cell (V : List Int) (i j : Nat) : Int :=
  if i == 0 || j == 0 then 0 else
  let a := min i j
  let b := max i j
  (if a == b then 2 else 1) * V.getD ((a-1)*(38-a)/2 + (b-a)) 0

def residual (d : Nat) (U V : List Int) (Q : List Price) (a : Nat) : Int :=
  let R := List.range 19
  let y := R.map fun j => dot (col 18 a) (R.map fun i => cell V i j)
  (R.map fun b =>
    let w := 2*(dot y (col 18 b) - U.getD a 0 - U.getD b 0) + price Q (a+b)
    let z := 2*((if a+b == 5 then 10^40 else 0) - 5^18 * cell V a b)
    let B := col 18 0
    let hi := min (B.getD a 0) (B.getD b 0)
    if a+b == 0 then w+z else
    if a == 0 || b == 0 then 0 else
    (if a+b ≥ d && a+b < 36 then min 0 w * hi else 0) +
    (if a+b ≥ 5 then min 0 z * hi else 0)).sum

def bound (d : Nat) (U V : List Int) (Q : List Price) : Int :=
  4 * dot U (col 18 0) + ((List.range 19).map (residual d U V Q)).sum

theorem distance9 :
    bound 9 row9 tri9 costs9 =
    11907827497641165803401036673353627281129472 := by rfl
theorem distance10 :
    bound 10 row10 tri10 costs10 =
    12137016539041334122518413621417470425300992 := by rfl

def base (f : Int) (Q : List Price) : Int :=
  2 * 10^40 * f + (Q.map fun (g,k,c) => c * bin2 (k+1) * (cap g:Int)).sum

-- Each of six nonnegative entries is the number of zeros of a projective
-- evaluation on the union. Entries are taken in increasing order.
def shapes (n t lo hi : Nat) : List (List Nat) :=
  match n with
  | 0 => if t == 0 then [[]] else []
  | k+1 =>
    ((List.range (min t hi + 1 - lo)).map (· + lo)).flatMap fun j =>
      if (k+1)*j > t || t-j > k*hi then []
      else (shapes k (t-j) j hi).map (j :: ·)

def maxCost (Q : List Price) (d : Nat) : Int :=
  ((List.range 3).map fun j =>
    let s := j+13
    ((shapes 6 s 0 (s-d)).map fun m =>
      (Q.map fun (g,_,c) => c * bin2 (m.count (s-g))).sum).foldl max 0
  ).foldl max 0

def valid (Q : List Price) (d : Nat) : Bool :=
  Q.all fun (g,k,c) => decide (d ≤ g ∧ g ≤ 12 ∧ 0 < k ∧ 0 ≤ c)

theorem check9 :
    (valid costs9 9, base 35 costs9, maxCost costs9 9) =
    (true,2296890196743210762044089975299907646390272,
     90032558283890295829564927191893934080) := by rfl
theorem check10 :
    (valid costs10 10, base 57 costs10, maxCost costs10 10) =
    (true,2556948850920323699040235482734194551947264,
     62627028296519096876822863374282915840) := by rfl

theorem comparisons :
    (11907827497641165803401036673353627281129472 : Int) >
      4*(2296890196743210762044089975299907646390272 +
        7553*90032558283890295829564927191893934080) ∧
    (12137016539041334122518413621417470425300992 : Int) >
      4*(2556948850920323699040235482734194551947264 +
        7621*62627028296519096876822863374282915840) := by decide

#print axioms pointCaps
#print axioms distance9
#print axioms distance10
#print axioms check9
#print axioms check10
#print axioms comparisons
end AJTPencil
