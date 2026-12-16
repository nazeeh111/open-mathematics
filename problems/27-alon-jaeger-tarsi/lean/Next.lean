import Higher
import NextWeights

namespace AJTNext
open AJTHigher
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem ordinary26 :
    test 26 12 9 0 3853536299620 1064949506608 2982613235 weights26 = true := by rfl

def coef (i j : Nat) := transform14.getD (16*i+j) 0
def size (n a : Nat) := (col n 0).getD a 0

def residual14 (a : Nat) : Int :=
  let left := (List.range 16).map fun j =>
    dot (col 14 a) ((List.range 15).map fun i => coef i j)
  let x := size 14 a
  ((List.range 16).map fun b =>
    let y := size 15 b
    let c := dot left (col 15 b) - row14.getD a 0 - column15.getD b 0
    let r := (if a+b == 5 then 10^32 else 0) - 5^14 * coef a b
    if a+b == 0 then c+r else
    if a == 0 || b == 0 then 0 else
    (if a+b ≥ 9 && a+b < 29 then min 0 c * min x y else 0) +
    (if a+b ≥ 5 then min 0 r * min (5*x) y else 0)).sum

def base14 := dot row14 (col 14 0) + ((List.range 15).map residual14).sum

def extra (rho : Nat) : Int :=
  (dot column15 (col 15 0) + 4 * dot column15 (col 15 rho)) / 5 +
    4 * ((if rho == 5 then 10^32 else 0) - 5^14 * coef 0 rho)

def weakest14 := base14 + (List.range 11).foldl
    (fun low i => min low (extra (5+i))) (extra 5)

theorem rank14 :
    weakest14 = 30521279935147250757592541871882240 := by rfl

-- Expand symmetric cells into both orientations, clearing halves.
def coeff17 (i j : Nat) : Int :=
  if i == 0 || j == 0 then 0 else
  let a := min i j
  let b := max i j
  (if a == b then 2 else 1) * triangle17.getD ((a-1)*(36-a)/2 + (b-a)) 0

def residual17 (a : Nat) : Int :=
  let R := List.range 18
  let y := R.map fun j => dot (col 17 a) (R.map fun i => coeff17 i j)
  (R.map fun b =>
    let w := dot y (col 17 b) - row17.getD a 0 - row17.getD b 0
    let z := (if a+b == 5 then 10^30 else 0) - 5^17 * coeff17 a b
    let hi := min (size 17 a) (size 17 b)
    if a+b == 0 then w+z else
    if a == 0 || b == 0 then 0 else
    (if a+b ≥ 10 && a+b < 34 then min 0 w * hi else 0) +
    (if a+b ≥ 5 then min 0 z * hi else 0)).sum

def check17 := 2 * dot row17 (col 17 0) + ((List.range 18).map residual17).sum

theorem order17 :
    check17 = 2 * 170031433148585931125038208760320 := by rfl

#print axioms ordinary26
#print axioms rank14
#print axioms order17
end AJTNext
