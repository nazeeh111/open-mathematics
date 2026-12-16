import Pencils
import IncidenceWeights

namespace AJTSupport
open AJTHigher
open AJTPencil (cell bin2 shapes)
set_option maxRecDepth 400000
set_option maxHeartbeats 600000000

def scale : Int := 10^46
def fall (n k : Nat) : Int :=
  ((List.range k).map fun j => ((n-j : Nat):Int)).foldl (· * ·) 1

-- Use the falling-factorial expression with a single positive denominator.
def denom : Int := fall 12 12 * fall 27 27
def choose (n k : Nat) : Int :=
  if k > n then 0 else fall n k / fall k k
def kernel (g h j : Nat) : Int :=
  let den := fall g j * fall (36-g) j
  let num := ((List.range (j+1)).map fun a =>
    (-1:Int)^(j-a) * choose j a * fall h a * (fall (g-h) (j-a))^2 *
      fall (36-2*g+h) a).sum
  denom/den * num

def gs (d : Nat) := (List.range (13-d)).map (· + d)
def nonneg (d : Nat) (xs : List Triple) : Bool :=
  xs.all fun (g,k,x) => decide (d ≤ g ∧ g ≤ 12 ∧ 0 < k ∧ 0 ≤ x)

def checkData (d : Nat) (row dual : List Int) (t p inc line : List Triple) : Bool :=
  decide (row.length = 19 ∧ dual.length = 171 ∧ row.getD 0 1 = 0 ∧ 0 < denom) &&
    nonneg d t && nonneg d p && nonneg d inc &&
    (p.all fun (g,j,_) =>
      decide (j ≤ g ∧ 0 < fall g j * fall (36-g) j ∧
        denom % (fall g j * fall (36-g) j) = 0)) &&
    (inc.all fun (_,s,_) => decide (13 ≤ s ∧ s ≤ 16)) &&
    (line.all fun (h,j,_) => decide (14 ≤ h ∧ h ≤ 17 ∧ j ≤ h-13))

def packing (g s : Nat) : Int :=
  (List.range (2*s-g-17)).reverse.foldl
    (fun a i => a*((36-g-i : Nat):Int)/((s-g-i : Nat):Int)) 1

def cost (t p inc : List Triple) (g : Nat) : Int :=
  (t.map fun (v,k,x) => if v == g then (k:Int)*x else 0).sum -
  (p.map fun (v,_,x) => if v == g then x else 0).sum -
  (inc.map fun (v,s,x) => if v == g then packing v s*x else 0).sum

def lowRow (d : Nat) (U V : List Int) (t p inc : List Triple) (a : Nat) : Int :=
  let R := List.range 19
  let y := R.map fun j => dot (col 18 a) (R.map fun i => cell V i j)
  (R.map fun b =>
    let w := 2*(dot y (col 18 b)-U.getD a 0-U.getD b 0) + cost t p inc (a+b)
    let z := 2*((if a+b == 5 then scale else 0)-5^18*cell V a b)
    let B := col 18 0
    let hi := min (B.getD a 0) (B.getD b 0)
    if a+b == 0 then w+z else
    if a == 0 || b == 0 then 0 else
    (if a+b ≥ d && a+b < 36 then min 0 w * hi else 0) +
    (if a+b ≥ 5 then min 0 z * hi else 0)).sum

def margin (d : Nat) (U V : List Int) (t p inc : List Triple) : Int :=
  4*dot U (col 18 0) + ((List.range 19).map (lowRow d U V t p inc)).sum -
    4*(2*scale*(if d == 9 then 35 else 57) +
        (t.map fun (_,k,x) => bin2 (k+1)*x).sum)

def charge (t p : List Triple) (g s : Nat) : Int :=
  denom*(t.map fun (a,_,x) => if a == g then x else 0).sum +
  (p.map fun (a,j,x) => if a == g then 2*x*kernel g (2*g-s) j else 0).sum

def large (d top : Nat) (t p : List Triple) : Bool :=
  (gs d).all fun g => (List.range (2*g-top)).all fun h =>
    decide (charge t p g (2*g-h) ≤ 0)

def pen (inc : List Triple) (g s : Nat) : Int :=
  (inc.map fun (a,u,x) => if a == g && s ≤ u then x else 0).sum

def pencilMax (d top : Nat) (t p inc : List Triple) : Int :=
  ((List.range (top-12)).map fun i =>
    let s := 13+i
    let prices := (gs d).map fun g => (s-g, charge t p g s, denom*pen inc g s)
    ((shapes 6 s 0 (s-d)).map fun z =>
      (prices.map fun (k,x,y) =>
        let m := z.count k
        x*bin2 m-y*m).sum).foldl max 0).foldl max 0

def lineMax (d : Nat) (inc adj : List Triple) : Int :=
  31 * ((List.range 4).map fun i =>
    let h := i+14
    ((List.range (h-d+1)).map fun z =>
      let g := h-z
      ((shapes 6 z 0 (h-13)).map fun m =>
        let pay := (inc.map fun (a,s,x) =>
          if a == g then x*((m.countP (fun j => h ≤ j+s) - 1 : Nat):Int)
          else 0).sum
        pay + (adj.map fun (l,j,x) =>
          if l == h then ((m.count j):Int)*x*(6*(z:Int)-h-5*(j:Int))
          else 0).sum).foldl max 0).foldl max 0).foldl max 0

def verify (d : Nat) (U V : List Int) (t p inc adj : List Triple)
    (rankThree : Bool) (target : Int) : Bool :=
  let top := if rankThree then 16 else 15
  let a := pencilMax d top t p inc
  let peak := if rankThree then denom * lineMax d inc adj else a
  checkData d U V t p inc adj && large d top t p &&
  (if rankThree then a == 0 else inc.isEmpty && adj.isEmpty) &&
  decide (0 < peak ∧ 4*(target-1)*peak < denom*margin d U V t p inc)

theorem pencilNine :
    verify 9 rows2_9 dual2_9 tangent2_9 psd2_9 through2_9 line2_9 false 155004 = true := by rfl
#print axioms pencilNine

theorem pencilTen :
    verify 10 rows2_10 dual2_10 tangent2_10 psd2_10 through2_10 line2_10 false 164441 = true := by rfl
#print axioms pencilTen

theorem planeNine :
    verify 9 rows3_9 dual3_9 tangent3_9 psd3_9 through3_9 line3_9 true 4416 = true := by rfl
#print axioms planeNine

theorem planeTen :
    verify 10 rows3_10 dual3_10 tangent3_10 psd3_10 through3_10 line3_10 true 7658 = true := by rfl
#print axioms planeTen

end AJTSupport
