import FifteenWeights

namespace AJTFifteen
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

-- Multiply by (1 + c z) one coordinate at a time.
def column (n w : Nat) : List Int :=
  (List.range n).foldl (fun p i =>
    let c : Int := if i < w then -1 else 4
    List.zipWith (fun x y => x+c*y) (p ++ [0]) (0::p)) [1]

def dot (x y : List Int) := (List.zipWith (· * ·) x y).sum

def ordinary (t : Nat) (y : List Int) : Int :=
  let n := 2*t+2
  ((List.range (n+1)).map fun j =>
    let p := (if t == 9 && j == n then 10^32 else 0) - dot (column n j) y
    let d := (if t == 10 && j == 5 then 10^32 else 0) + 5^t * y.getD j 0
    if j == 0 then p+d else
      (if j ≥ 8 && (t == 9 || j < n) then min 0 p * 5^t else 0) +
      (if j ≥ 5 then min 0 d * 5^(n-t) else 0)).sum

theorem rankNine : ordinary 9 nine = 605528402734454517009521479532937216 := by rfl
theorem rankTen : ordinary 10 ten = 65160095515118439691352662681780224 := by rfl

def H : List Int := [1,0,0,0,0,12,4,8]
def localRows := List.range 8
def outsideRows := List.range 16
def transform (i j : Nat) := splitY.getD (16*i+j) 0
def margin (i : Nat) := splitY.getD (128+i) 0
def dm (i : Nat) := splitY.getD (136+i) 0
def last := splitY.getD 144 0

def constant : Int := last + (localRows.map fun i =>
  margin i * 5^3 * dot H (localRows.map fun a => (column 7 a).getD i 0) +
  dm i * 5^5 * (column 7 0).getD i 0).sum

def primal (a : Nat) : Int :=
  let row := outsideRows.map fun j => dot (column 7 a) (localRows.map fun i => transform i j)
  (outsideRows.map fun b =>
    let r := (if a+b == 22 then 10^35 else 0) - margin a - dot row (column 15 b)
    if a+b == 0 then r else if a+b ≥ 8 then min 0 r * 5^10 else 0).sum

def fibers (j : Nat) : Int :=
  let row := localRows.map fun i => 5^10 * transform i j - dm i
  (hist.map fun h =>
    if (j == 0 && h == H) || (j ≥ 2 && (h.take (5-j)).all (· == 0)) then
      min 0 (dot h row - (if j == 0 then last else 0)) * 5^10
    else 0).sum

def split := constant + (localRows.map primal).sum + (outsideRows.map fibers).sum
theorem splitBound : split = 235265250854102736018135680650946155762 := by rfl

#print axioms rankNine
#print axioms rankTen
#print axioms splitBound
end AJTFifteen
