import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic

/-! Arithmetic of affine expressions in two variables on the unit
square, with signed slopes and a bound for the remainder. The result
of an inverse is used only when the argument tests positive. -/
namespace Prophet58.Moment

structure Jet where
  c : ℤ
  x : ℤ
  y : ℤ
  error : ℤ

namespace Jet

def S : ℤ := 100000000000000

def amp (z : ℤ) : ℤ := z.natAbs

def width (a : Jet) := amp a.x + amp a.y + a.error
def lower (a : Jet) := a.c - a.width
def size (a : Jet) := amp a.c + a.width
def passes (a : Jet) : Bool := decide (0 < a.lower)

def flat (c : ℤ) : Jet := ⟨c,0,0,0⟩
def whole (n : ℕ) : Jet := flat ((n:ℤ)*S)
def coeff (p q : ℕ) : Jet := ⟨(p:ℤ)*S/q,0,0,1⟩

def add (a b : Jet) : Jet :=
  ⟨a.c+b.c,a.x+b.x,a.y+b.y,a.error+b.error⟩

def sub (a b : Jet) : Jet :=
  ⟨a.c-b.c,a.x-b.x,a.y-b.y,a.error+b.error⟩

def mul (a b : Jet) : Jet := ⟨
  a.c*b.c/S,
  (a.x*b.c+a.c*b.x)/S,
  (a.y*b.c+a.c*b.y)/S,
  (amp a.c*b.error+amp b.c*a.error+a.width*b.width)/S+4⟩

instance : Add Jet := ⟨add⟩
instance : Sub Jet := ⟨sub⟩
instance : Mul Jet := ⟨mul⟩

def widen (a : Jet) (r : ℤ) : Jet := ⟨a.c,a.x,a.y,a.error+r⟩

def inv (a : Jet) : Jet :=
  let t := flat (S*S/a.c)
  let r := whole 1-t*a
  (t*(whole 1+r)).widen (r.size*r.size/a.lower+1)

def horner (x : Jet) (j : ℕ) : ℕ → Jet
  | 0 => whole 1
  | n+1 => whole 1 + (x * coeff 1 j) * horner x (j+1) n

def rho (d x : Jet) := x * horner (d*x) 2 6

def step (d h r v b : Jet) (j : ℕ) (t : Jet) :=
  r+whole (j+1)*d*b+whole j*h*v +
    (whole (j+1)*(whole 1-whole (j+1)*d*h)*b*v)*t.inv

structure Terms where
  t0 : Jet
  t1 : Jet
  t2 : Jet
  t3 : Jet

def terms (d e r v : Jet) : Terms :=
  let h := d+e
  let b := v-e*r
  let t3 := step d h r v b 3 (whole 2)
  let t2 := step d h r v b 2 t3
  let t1 := step d h r v b 1 t2
  let t0 := step d h r v b 0 t1
  ⟨t0,t1,t2,t3⟩

def Terms.valid (t : Terms) :=
  t.t3.passes && t.t2.passes && t.t1.passes && t.t0.passes

def tiltL (d e : Jet) := coeff 27 10 + (coeff 1 2*e-coeff 3 10*d)
def tiltR (d e : Jet) := coeff 27 10 - e*e - coeff 65 100*d
def target (d e : Jet) :=
  coeff 15265 100000 + (coeff 1175 10000*e -
    coeff 15 1000*(e*e) - coeff 1 10*(d*e) - coeff 103 1000*(d*d))
def cube (d : Jet) := d*(d*d)
def correction (d e : Jet) :=
  (d*(d+e)+e*e)*coeff 1 12 -
    cube (d+e)*(cube d+cube e)*coeff 1 120

def number (d e : Jet) :=
  let a := correction d e
  coeff 1 2 - whole 2*a +
    (tiltL d e + tiltR d e - e*(coeff 1 2-a))*target d e

def score (d e : Jet) : Bool :=
  let r := rho d (tiltL d e)
  let w := rho (d+e) (tiltR d e)
  let v := whole 1+d*w
  let t := terms d e r (whole 1)
  let u := terms e d w v
  let z := number d e
  let g := horner (whole 0-z) 1 11
  t.valid && u.valid &&
    (g - coeff 399 1000*(t.t0.inv+v*u.t0.inv)).passes

def box (i j m : ℕ) :=
  let unit := S / (2*(m:ℤ))
  let d : Jet := ⟨(2*(i:ℤ)+1)*unit,unit,0,0⟩
  let e : Jet := ⟨(2*(j:ℤ)+1)*unit,0,unit,0⟩
  decide (4*(i+j)*max i j > m*m) ||
    (decide (2*(m:ℤ)*unit=S) && score d e)

def cover : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,j,m => box i j m
  | n+1,i,j,m => box i j m ||
      (cover n (2*i) (2*j) (2*m) && cover n (2*i+1) (2*j) (2*m) &&
        cover n (2*i) (2*j+1) (2*m) && cover n (2*i+1) (2*j+1) (2*m))

end Jet
end Prophet58.Moment
