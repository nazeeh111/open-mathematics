import Higher
import ExtraWeights

namespace AJTExtra
open AJTHigher
set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

def cell (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

def first (m l : Nat) (Y : List (List (List Int))) (a : Nat) : List (List Int) :=
  (List.range (m+1)).map fun j =>
    (List.range (l+1)).map fun k =>
      dot (col 15 a) (Y.map (fun g => cell g j k))

def row (m l : Nat) (U : List Int) (V : List (List Int))
    (Y : List (List (List Int))) (a : Nat) : Int :=
  let J := List.range (m+1)
  let K := List.range (l+1)
  let left := first m l Y a
  let x := (col 15 0).getD a 0
  let Ya := Y.getD a []
  (J.map fun b =>
    let middle := K.map fun k => dot (col m b) (left.map fun w => w.getD k 0)
    (K.map fun c =>
      let t := a+b+c
      let cap := ((col m 0).getD b 0) * ((col l 0).getD c 0)
      let p := dot middle (col l c) - U.getD a 0 - cell V b c
      let d := (if t == 5 then 10^32 else 0) - 5^15 * cell Ya b c
      if t == 0 then p+d else
      if a == 0 || b+c == 0 then 0 else
      (if t ≥ 9 && t < 31 && (m == 0 || c != 1) then min 0 p * min x cap else 0) +
      (if t ≥ 5 && (m == 0 || (a+b ≥ 2 && (t > 6 || c ≤ 1))) then
         min 0 d * min (5*x) cap else 0)).sum).sum

def prices (m l : Nat) (U : List Int) (V : List (List Int))
    (Y : List (List (List Int))) : Int :=
  dot U (col 15 0) + ((List.range 16).map (row m l U V Y)).sum

def margins (m l r : Nat) (V : List (List Int)) (Y : List (List (List Int))) : Int :=
  let h := List.zipWith (fun a b => (a + 4*b)/5) (col l 0) (col l r)
  dot (col m 0) (V.map (fun v => dot h v)) +
    4 * ((if r == 5 then 10^32 else 0) - 5^15 * cell (Y.getD 0 []) 0 r)

def two : Int :=
  let f := fun r => margins 0 16 r twoV twoY
  prices 0 16 twoU twoV twoY +
    (List.range 11).foldl (fun x i => min x (f (6+i))) (f 6)

def three : Int :=
  prices 11 5 threeU threeV threeY + margins 11 5 5 threeV threeY

theorem twoBlocks : two = 1342498256701784781611981319441408 := by rfl
theorem threeBlocks : three = 17852229896632186901413514315570688 := by rfl
#print axioms twoBlocks
#print axioms threeBlocks
end AJTExtra
