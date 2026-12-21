import Types

/-!
Kernel arithmetic for the five integer certificates. For the circular factors
use u² = 1-u and the trace from the real quadratic field. The two variables
of the circular polynomial are evaluated at B and B^(t+1), where B=2^160.
Reverse the exponents on the multiplier side and read the central digit.
The coefficient estimate and identification with character sums are in
the paper. The code performs the integer computations only.
-/
namespace AJT.Cubic

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def digit (n : Nat) : Int := Int.ofNat (1 <<< (160*n))

def times (x y : Int × Int) : Int × Int :=
  (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1-x.2*y.2)

def many (n : Nat) (x : Int × Int) : Int × Int :=
  (List.range n).foldl (fun v _ => times v x) (1,0)

/-- Product on the circular coordinates with Y=X^(t+1). -/
def circular (t a b : Nat) : Int × Int :=
  let X := digit 1
  let Y := digit (t+1)
  let h := times (many a (1-Y,X-Y)) (many b (1-X,Y-X))
  let z := (1 + 2*X + 2*Y)^(t-a-b)
  (h.1*z,h.2*z)

def readDigit (t : Nat) (z : Int) : Int :=
  let y := digit (t*(t+2))
  let b := digit 1
  ((z+y/2)/y+b/2)%b-b/2

def ordinary (n w : Nat) : List Int :=
  (List.range n).foldl (fun p i =>
    let c : Int := if i < w then -1 else 4
    List.zipWith (fun x y => x+c*y) (p ++ [0]) (0::p)) [1]

def pack (t : Nat) (rows : List Entry) : Int × Int :=
  rows.foldl (fun v e =>
    let (a,b,l,x) := e
    let p := x * digit (t*(t+2)-(a+(t+1)*b))
    if l == 0 then (v.1 + (if a == b then p else 2*p),v.2)
    else (v.1,v.2+2*p)) (0,0)

/-- The two packed polynomials for MG-alpha. -/
def combined (d : System) (x y : Nat) : Int × Int :=
  let wt := (ordinary d.s x).flatMap fun k => (ordinary d.r y).map (k * ·)
  let rows := (d.alpha.map (pack d.t))
  let part := (List.zipWith (fun k u => (k*u.1,k*u.2)) wt rows).foldl
    (fun v w => (v.1+w.1,v.2+w.2)) (0,0)
  let goal := pack d.t ((List.range (d.t+1)).map fun a => (a,0,1,(d.scale : Int)))
  (-part.1, wt.getLast?.getD 0 * goal.2 - part.2)

/-- The traces of h and u*h are 2a-b and 3b-a for h=a+bu. -/
def coefficient (d : System) (x y a b z : Nat) : Int :=
  let v := combined d x y
  let h := circular d.t a b
  let p := 2*h.1-h.2
  let q := if z == 0 then 2*p else 3*h.2-h.1
  readDigit d.t (v.1*p + v.2*q) / 2

def light (s r t w m : Nat) : Nat :=
  min m s + 2*min (m-s) t + w*min (m-s-t) r

def possible (s r t w m : Nat) : Bool :=
  decide ((s+r+t ≤ m ∨ 8 ≤ light s r t w (m+1)) ∧
          (s+r+t ≤ m+1 ∨ 12 ≤ light s r t w (m+2)))

def allowed (d : System) (x y j : Nat) : Bool :=
  (decide (d.g ≤ x+y+j) || (d.s == 3 && x == 3)) &&
  possible (d.s-x) (d.r-y) (d.t-j) d.w (d.c-1)

def checks (d : System) : Bool :=
  let n := (d.s+1)*(d.r+1)
  d.scale > 0 && d.alpha.length == n &&
  (List.range n).all fun k =>
    let x := k / (d.r+1)
    let y := k % (d.r+1)
    (d.alpha.getD k []).all fun e =>
      let (a,b,l,q) := e
      let w := x+d.w*y+2*(a+b)
      decide (a+b ≤ d.t ∧ (l = 1 ∨ (l = 0 ∧ b ≤ a)) ∧
          (0 ≤ q ∨ (l = 0 ∧ 0 < w ∧ w < 8)))

def least (d : System) (x y : Nat) : Int :=
  let rows := (List.range (d.t+1)).flatMap fun j =>
    (List.range (j+1)).flatMap fun a =>
      ([0,1] : List Nat).filterMap fun z =>
        if (z == 1 || j-a ≤ a) && allowed d x y j then some (coefficient d x y a (j-a) z)
        else none
  rows.foldl min (10^50)

def lower (d : System) : Int :=
  let rows := (List.range (d.s+1)).flatMap fun x =>
    (List.range (d.r+1)).map fun y => least d x y
  if checks d then coefficient d 0 0 0 0 0 + (5^d.c-1) * rows.foldl min (10^50)
  else 0

end AJT.Cubic
