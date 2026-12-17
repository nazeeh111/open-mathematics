import Std

/-!
# Coefficient tests for the contact order

Arithmetic on the five coefficients in ascending powers of d. The only
multiplication by a nonconstant factor in the checker is by a*d. We keep
a fifth-degree overflow sentinel and require it to vanish. The comparisons
are of 256 times the difference at d=(3+y)/4. The eight-cycle calculation
uses paths with conditioning on the first vertex.
-/
namespace IrvingLeather.ContactTests

set_option maxHeartbeats 0
set_option maxRecDepth 50000

structure P where
  o : Int
  a : Int
  b : Int
  c : Int
  e : Int
  overflow : Bool := false

def plus (u v : P) : P :=
  ⟨u.o+v.o,u.a+v.a,u.b+v.b,u.c+v.c,u.e+v.e,u.overflow || v.overflow⟩

instance : Add P := ⟨plus⟩

def times (k : Int) (u : P) : P :=
  ⟨k*u.o,k*u.a,k*u.b,k*u.c,k*u.e,u.overflow⟩

def shift (k : Nat) (u : P) : P :=
  ⟨0,k*u.o,k*u.a,k*u.b,k*u.c,u.overflow || u.e != 0⟩

def ok (u v : P) (tie : Bool := false) : Bool :=
  let p := u + times (-1) v
  let z := 256*p.o + 192*p.a + 144*p.b + 108*p.c + 81*p.e
  !p.overflow && (if tie then z == 0 else decide (0 < z)) &&
  0 ≤ 64*p.a + 96*p.b + 108*p.c + 108*p.e &&
  0 ≤ 16*p.b + 36*p.c + 54*p.e &&
  0 ≤ 4*p.c + 12*p.e && 0 ≤ p.e

def one : P := ⟨1,0,0,0,0,false⟩
def rate : P := ⟨0,1,9,16,8,false⟩  -- q(1+8q)
def penalty (h : Int) := times h ⟨0,0,1,2,1,false⟩ -- h*q^2
def mixed (k : Nat) := times k ⟨0,0,1,1,0,false⟩ -- k*d*q

def bin (v : P) (j : Nat) := v + shift j v

def marks (k r : Nat) :=
  (List.range k).foldl (fun v i => bin v (if i < r-k then 2 else 1)) one

def line (n : Nat) := marks 4 8 + times ((n : Int)-8) rate

def H (a b : Nat) : Int := (8 : Int)*(a+b)-(a: Int)*b-48

/-- For fixed i, a+b should be as large as possible. To minimize a*b
    take one argument as small as possible, testing either endpoint. -/
def overSplits (r : Nat) (f : Nat → Nat → Int) :=
  [2,3,4].foldl (fun h i =>
    if i+2 ≤ r && r ≤ i+4 then max h (f i (r-i)) else h) (-48)

def cap (r n : Nat) :=
  let u := min n 12
  overSplits r fun i _ =>
    let a := max i (u-6)
    H a (u-a)

def cap3 (r m : Nat) :=
  max 0 (overSplits r (fun i j => H (min 6 (i+m)) j))

def width (n : Nat) : P :=
  let u := if n < 16 then n*n/3 else min (n*n/3) (10*n-72)
  let t := n/3*((n+1)/3)*((n+2)/3)
  let v := if n < 16 then t else min t ((19*u+54*(n-12))/15)
  ⟨1,n,u,v,0,false⟩

def link (n r a : Nat) : P :=
  let p := n-r
  let l := if r == 8 then 4 else 6
  let h := min (l+2) ((p+min p 8)/4)
  let w := h*h/4+2*min h l
  shift a (marks 3 (r-a) + (⟨0,h,w,0,0,false⟩ : P))

def broad := (List.range 57).all fun n => ok (line 56) (width n)

def small := (List.range 16).all fun n =>
  ok (line 56) ((List.range 4).foldl (fun v i => bin v ((n+i)/4)) one)

def options : List (Nat × Nat) :=
  [1,2].flatMap fun a => [3,4,5,6].map fun j => (a+j,a)

def endTest (n r a : Nat) : Bool :=
  let w := width (n-a) + link n r a
  let h := n-r
  ok (line n) (w + penalty (cap r n)) (n == 8 && r == 8) &&
  ok (line n + penalty (5*((8-n : Nat) : Int))) w (n == 8 && r == 8) &&
  ok (marks 4 r + times h rate) (w + mixed (min (3*h) 18)) (n == r)

def ends := (List.range 57).all fun n =>
  options.all fun (r,a) => n < r || endTest n r a

def fourTest (n r a t b : Nat) :=
  let u := marks 4 r + penalty (cap r r) + times (n-r : Nat) rate
  let v := width (n-a-b) + link n r a + link n t b + penalty (max 0 (cap t n))
  ok u v

def four (r a : Nat) := (List.range 57).all fun n =>
  options.all fun (t,b) => n ≤ r+t || fourTest n r a t b

def threeTest (s i j k : Nat) :=
  let u := if k < 4 then k*k/4 else min (k*k/4) (3*k-8)
  let e := fun m : Nat => if m == 3 then 1 else 2
  let h := 3+(i-3)+(j-3)+min (i-3) (j-3) + k*(e i+e j)
  let w := u+h
  let v := marks 3 j + (⟨-1,k,w,0,0,false⟩ : P)
  let m := if k == 0 then e i else i+k
  ok (penalty (cap (i+s) (i+s)) + times (k+j) rate)
    (bin v s + penalty (cap3 (j+s) m))

def three (s : Nat) := [3,4,5,6].all fun i => [3,4,5,6].all fun j =>
  (List.range (31-i-j)).all (threeTest s i j)

def path : List Nat → P
  | [] => one
  | [a] => bin one a
  | a :: b :: rest => path (b :: rest) + shift a (path rest)

def octagon (a b c d e f g h : Nat) :=
  let r := a+c+e+g
  let t := b+d+f+h
  let z := path [b,c,d,e,f,g,h] + shift a (path [c,d,e,f,g])
  ok (marks 4 r + penalty (cap r r) + times t rate)
     (z + penalty (max 0 (cap t (r+t))))

def each (f : Nat → Bool) := f 1 && f 2

def cycles := each fun a => each fun b => each fun c => each fun d =>
  each fun e => each fun f => each fun g => each fun h => octagon a b c d e f g h

def caps :=
  [4,5,6,7,8].all fun r => (List.range 13).all fun n =>
    n < r || [2,3,4].all fun i => i+2 > r || i+4 < r ||
      (List.range 7).all fun a => a < i ||
        (List.range 7).all fun b => b < r-i || a+b > n || H a b ≤ cap r n

def two :=
  [2,3,4].all fun u => [2,3,4].all fun l => [2,3,4].all fun w =>
    (List.range (13-u)).all fun i => (List.range (13-l)).all fun j =>
      let a := u+i
      let b := l+j
      (List.range (13-a-w)).all fun k =>
        let c := w+k
        let h := H (a+c) b
        (h ≥ cap (w+l) (w+l)) && (0 ≤ h || b ≤ 3)

def widths := (List.range 41).all fun i =>
  let n := i+16
  let u := min (n*n/3) (10*n-72)
  let s := min u (3*(n-3)+(n-3)^2/4)
  let t := 19*u+54*(n-12)
  10*s+9*(16*n-144) ≤ t && 15*((n-1)^2/4) ≤ t &&
  (List.range n).all fun j =>
    let k := j+1
    min 4 k*(n-k)+12*(k-4)+48 ≤ 4*(n-k)+12*k &&
    (k < 2 || min 2 (k-2)*(n-k)+12*(k-4)+48 ≤ 2*(n-k)+12*k)

theorem budgets : caps = true ∧ widths = true := by decide +kernel
theorem twoTests : two = true := by decide +kernel
theorem broadTests : broad = true ∧ small = true := by decide +kernel
theorem octagons : cycles = true := by decide +kernel
theorem allExteriors : ends = true := by decide +kernel
theorem threeTests : three 1 = true ∧ three 2 = true := by decide +kernel
theorem fourTests : options.all (fun (r,a) => four r a) = true := by decide +kernel

#print axioms budgets
#print axioms twoTests
#print axioms broadTests
#print axioms octagons
#print axioms allExteriors
#print axioms threeTests
#print axioms fourTests

end IrvingLeather.ContactTests
