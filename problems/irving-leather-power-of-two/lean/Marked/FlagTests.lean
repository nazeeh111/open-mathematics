import Std

/-!
# Arithmetic of the flag-pair estimates

A polynomial is a list of integer coefficients, constant first, and one
positive denominator. Products are ordinary convolution. The tests compare
eighth powers after clearing positive denominators. The bounded-interval
row uses v = 3u/(5(1+u)). Its transformed leading coefficient also checks
the closed endpoint. This is a finite kernel check of the algebraic sign
certificates using separate arithmetic from the Python code.
-/

namespace IrvingLeather.FlagTests

set_option maxHeartbeats 0
set_option maxRecDepth 24000

def plus : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a :: xs, b :: ys => (a+b) :: plus xs ys

def times (a : Int) (p : List Int) : List Int := p.map (a * ·)

def conv (a : List Int) : List Int → List Int
  | [] => []
  | [b] => times b a
  | b :: bs => plus (times b a) (0 :: conv a bs)

structure P where
  num : List Int
  den : Nat

instance (n : Nat) : OfNat P n := ⟨⟨[n],1⟩⟩
instance : Mul P := ⟨fun a b => ⟨conv a.num b.num, a.den*b.den⟩⟩
instance : Neg P := ⟨fun a => ⟨times (-1) a.num, a.den⟩⟩
instance : Add P := ⟨fun a b =>
  if a.den == b.den then ⟨plus a.num b.num, a.den⟩
  else ⟨plus (times b.den a.num) (times a.den b.num), a.den*b.den⟩⟩
instance : Sub P := ⟨fun a b => a + (-b)⟩

def powP (p : P) : Nat → P
  | 0 => 1
  | n+1 => (powP p n)*p

instance : Pow P Nat := ⟨powP⟩

def strict (p : P) : Bool :=
  0 < p.den && 0 < p.num.headD 0 && p.num.all (0 ≤ ·)

def atZero (p : P) : Bool :=
  0 < p.den && p.num.headD 0 == 0 &&
  p.num.all (0 ≤ ·) && p.num.any (0 < ·)

/-- Homogenize a nonempty coefficient list to degree one less than its length. -/
def hom : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: rest =>
    let d := rest.length
    plus (times (a * (5:Int)^d) (powP ⟨[1,1],1⟩ d).num)
      (0 :: times 3 (hom rest))

def bounded (p : P) : Bool :=
  let q := hom p.num
  0 < p.den && q.length == p.num.length &&
  0 < q.headD 0 && 0 < q.getLast?.getD 0 && q.all (0 ≤ ·)

def v : P := ⟨[0,1],1⟩
def half : P := ⟨[1],2⟩
def T (t : P) := t*half
def r (t : P) := T t-1
def z (t : P) := T t^2 + t^2 - 1
def w (t : P) := T t^2 + t - 1
def f (t : P) := 2*t^2 - 1
def g (t : P) := 3*t^2 - 2
def r8 (t : P) := (g t * z t)^2
def s8 (t : P) (small : Bool) :=
  if small then f t^2*t^2*g t*w t^4 else f t^4*z t^4
def charge (t : P) (small : Bool) := if small then w t else z t
def mass (t : P) (small : Bool) := T t^2 + charge t small

def twoShared (t : P) :=
  let a := t^2-1
  r8 t - (mass t false^2 + 2*a*T t^2+a^2)^2

def mixed (t : P) (small : Bool) :=
  let s := mass t small
  let x := t-1
  let h := (s+2*x*T t+x^2)^2+2*r t*(s+x*T t)^2+(r t^2+z t)*s^2
  r8 t * s8 t small - h^4

def singles (t : P) (i j : Bool) :=
  let x := t-1
  s8 t i * s8 t j - (mass t i * mass t j + 2*x*T t^2+x^2)^8

def t0 := 2+v

theorem pairs :
    0 < (twoShared t0).den ∧ (twoShared t0).num.all (· == 0) = true ∧
    strict (mixed t0 false) = true ∧ strict (mixed t0 true) = true ∧
    atZero (singles t0 false false) = true ∧
    strict (singles t0 false true) = true ∧
    strict (singles t0 true true) = true := by decide +kernel

def unary (test : P → Bool) (t a c b d8 c2 : P) : Bool :=
  let h := a^2+2*r t*c2+(r t^2+z t)*b^2
  let check := fun (i : Bool) =>
    test (s8 t i * d8 - (a+2*r t*c+(r t^2+charge t i)*b)^8)
  test (r8 t * d8 - h^4) && check false && check true

def free := unary strict t0 (t0^2) t0 1 (t0^8) (t0^2)

def short :=
  let u := 2*t0-1
  unary bounded t0 (u^2) (u*t0) (t0^2) (u^8*f t0^2) ((u*t0)^2)

def gram :=
  let y := (⟨[6],5⟩ : P) + v
  let t := y^2 + (⟨[29],25⟩ : P)
  let h := y^2+2*t*y+2*t-1
  let d := 2*(t-1)^2
  let c := t*h-y*d
  unary strict t ((2*t-1)*h+y*y*d) c (h+d) (h^8*f t^2) (c^2)

def longPath :=
  let t := 2*(1+v)^2
  let a := t^2+t-1
  let c := (⟨[8],5⟩ : P)*t*(1+v)
  strict (c^2-a*t) && unary strict t a c t (f t^4) (a*t)

theorem freeTests : free = true := by decide +kernel
theorem longTests : longPath = true := by decide +kernel
theorem boundedTests : short = true := by decide +kernel
theorem gramTests : gram = true := by decide +kernel

#print axioms pairs
#print axioms freeTests
#print axioms longTests
#print axioms boundedTests
#print axioms gramTests

end IrvingLeather.FlagTests
