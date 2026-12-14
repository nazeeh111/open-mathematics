import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Bivariate binary Laurent polynomials. A list represents a sum
of monomials with coefficient one. Cancellation of equal terms
makes no assumption about the values of the variables. -/
namespace Gap
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

abbrev Exp := Int × Int
abbrev Bin := List Exp

def flip (m : Exp) : Bin → Bin
 | [] => [m]
 | a::p => if m=a then p else a::flip m p

def add : Bin → Bin → Bin
 | [],q => q
 | m::p,q => flip m (add p q)

def shift (m : Exp) (p : Bin) : Bin :=
  p.map (fun n => (m.1+n.1,m.2+n.2))

def mul : Bin → Bin → Bin
 | [],_ => []
 | m::p,q => add (shift m q) (mul p q)

section Values
variable {K : Type*} [CommRing K]

def term (t x : Kˣ) (m : Exp) : K := ↑(t^m.1*x^m.2 : Kˣ)
def eval (t x : Kˣ) : Bin → K
 | [] => 0
 | m::p => term t x m + eval t x p

theorem twice (char : (2:K)=0) (u : K) : u+u=0 := by rw [←two_mul,char,zero_mul]

theorem value_flip (char : (2:K)=0) (t x : Kˣ) (m : Exp) (p : Bin) :
    eval t x (flip m p)=term t x m+eval t x p := by
  induction p with
  | nil => rfl
  | cons h l ih =>
    rw [flip]
    split
    · subst h; rw [eval,←add_assoc,twice char,zero_add]
    · rw [eval,eval,ih,add_left_comm]

theorem value_add (char : (2:K)=0) (t x : Kˣ) (p q : Bin) :
    eval t x (add p q)=eval t x p+eval t x q := by
  induction p with
  | nil => rw [eval,zero_add];rfl
  | cons m p ih => rw [add,value_flip char,eval,ih,add_assoc]

theorem value_shift (t x : Kˣ) (m : Exp) (p : Bin) :
    eval t x (shift m p)=term t x m*eval t x p := by
  induction p with
  | nil => simp [shift,eval]
  | cons n p ih =>
    change eval t x ((m.1+n.1,m.2+n.2)::shift m p)=_
    rw [eval,eval,ih,mul_add]
    congr 1
    simp only [term,zpow_add,Units.val_mul]
    ring

theorem value_mul (char : (2:K)=0) (t x : Kˣ) (p q : Bin) :
    eval t x (mul p q)=eval t x p*eval t x q := by
  induction p with
  | nil => simp [eval,mul]
  | cons m p ih => rw [mul,value_add char,value_shift,ih,eval,add_mul]

theorem check_zero (char : (2:K)=0) (t x : Kˣ) (p q : Bin)
    (h : add p q=[]) : eval t x p=eval t x q := by
  apply add_right_cancel (b:=eval t x q)
  rw [←value_add char,h,twice char,eval]

end Values
#print axioms value_mul
#print axioms check_zero
end Gap
