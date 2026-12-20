import Types

/-!
Kernel arithmetic for the six integer certificates. For the circular factors
use u² = 1-u and the trace from the real quadratic field. The two variables
of the circular polynomial are evaluated at B and B^(t+1), where B=2^160.
Reverse the exponents on the multiplier side and read the central digit.
The coefficient estimate and identification with character sums are in
the paper. The code performs the integer computations only.
-/
namespace AJT.Incidence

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

def allowed (d : System) (x y j z : Nat) : Bool :=
  decide (d.g ≤ x+y+j) &&
  possible (d.s-x) (d.r-y) (d.t-j) d.w (d.c-1) &&
  !(d.c == 8 && x == 2 && j ≤ 1) &&
  !(d.s == 7 && ((x == 1 && j ≤ 2) || (x == 3 && j == 0 && z == 0)))

def factorial (n : Nat) : Nat := (List.range n).foldl (fun a b => a*(b+1)) 1

def binom (n k : Nat) : Nat :=
  if n < k then 0 else factorial n / (factorial k * factorial (n-k))

def rule (d : System) (i j z : Nat) (key : Rule) : Nat × Nat × Bool :=
  let pair := i == 2
  let one := i == 1 && j ≤ 4
  let h := if one then 3 else 0
  match key with
  | .pp => ((pair && j ≤ 3).toNat,16,d.s == 8)
  | .zero => ((i == 3 && j == 0 && z == 0).toNat,4,d.s == 8)
  | .triple => ((i == 3 && j ≤ 2).toNat,72,d.s == 8)
  | .near => ((i == 1 && j ≤ 5).toNat + one.toNat,8,d.s == 7)
  | .total2 => ((pair && j ≤ 3).toNat + (pair && j ≤ 2).toNat + h,48,d.s == 7)
  | .fourTwo => ((pair && j ≤ 4).toNat,84,d.s == 7)
  | .joint => ((5*pair.toNat + 4*(i == 3).toNat)*(decide (j ≤ 2)).toNat,280,d.s == 7)
  | .mix => ((pair && j ≤ 2).toNat + h,24,d.s == 7)
  | .pure => ((j == 0 && i > 0).toNat,24,d.s == 7)
  | .jone => ((j == 1).toNat,100,d.s == 7)
  | .mask x y m =>
    (binom (d.s-i) (d.s-x) * binom (d.t-j) (d.t-y),
     5^m * binom d.s x * binom d.t y,
     d.c == 8 && x ≤ d.s && y ≤ d.t && m < 8 &&
       (decide (x+y ≤ m+2) || !possible (d.s-x) 0 (d.t-y) 2 (7-m)))

def checks (d : System) : Bool :=
  let n := (d.s+1)*(d.r+1)
  d.scale > 0 && d.alpha.length == n &&
  d.beta.all (fun v => (rule d 0 0 0 v.1).2.2) &&
  (List.range n).all fun k =>
    let x := k / (d.r+1)
    let y := k % (d.r+1)
    (d.alpha.getD k []).all fun e =>
      let (a,b,l,q) := e
      let w := x+d.w*y+2*(a+b)
      decide (a+b ≤ d.t ∧ (l = 1 ∨ (l = 0 ∧ b ≤ a)) ∧
          (0 ≤ q ∨ (l = 0 ∧ 0 < w ∧ w < 8)))

def penalty (d : System) (x j z : Nat) : Nat :=
  (d.beta.map fun v => v.2*(rule d x j z v.1).1).sum

def cost (d : System) : Nat :=
  (d.beta.map fun v => v.2*(rule d 0 0 0 v.1).2.1).sum

def score (d : System) (x y a b z : Nat) : Int :=
  coefficient d x y a b z + penalty d x (a+b) z

def least (d : System) (x y : Nat) : Int :=
  let rows := (List.range (d.t+1)).flatMap fun j =>
    (List.range (j+1)).flatMap fun a =>
      ([0,1] : List Nat).filterMap fun z =>
        if (z == 1 || j-a ≤ a) && allowed d x y j z then some (score d x y a (j-a) z)
        else none
  rows.foldl min (10^50)

def lower (d : System) : Int :=
  let rows := (List.range (d.s+1)).flatMap fun x =>
    (List.range (d.r+1)).map fun y => least d x y
  if checks d then score d 0 0 0 0 0 + (5^d.c-1) * rows.foldl min (10^50) - cost d
  else 0

end AJT.Incidence
