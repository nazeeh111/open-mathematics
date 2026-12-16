import Std

/-! The finite residue test and the counting inequalities in the
single-displacement proof. Residues are computed in natural numbers. -/
namespace MoveBounds
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

def G (r u h : Nat) : Nat :=
  let d := 2*r+1
  let a := (3*d - h*u%(2*d))%(2*d)
  let j := ((r+1+d - h%d)*u)%d
  let x := if j%2=0 then j+d else j
  ((if a<u then 1 else 0) + (if x<2*u then 1 else 0) +
    (if x+2*d<2*u then 1 else 0) + (u-1)/2)%2

def passes (r u : Nat) : Bool :=
  (List.range (r-1)).all (fun i => G r u (i+1) == 0) &&
  (((List.range (r+1)).map (fun i => G r u (r+i))).sum%2 == 0)

private def test (i j : Nat) : Bool :=
  let r := i+1
  let d := 2*r+1
  let u := 2*j+1
  !(decide (u<2*d) && (Nat.gcd u d == 1) && passes r u) ||
  ((d==3 && u==5) || (d==11 && u==15))

private theorem calculation : (List.range 12).all
    (fun i => (List.range 25).all fun j => test i j) = true := by decide +kernel

theorem finite (r u : Nat) (pos : 0<r) (small : 2*r+1≤25) (odd : u%2=1)
    (bound : u<2*(2*r+1)) (unit : Nat.gcd u (2*r+1)=1) (ok : passes r u=true) :
    (2*r+1=3 ∧ u=5) ∨ (2*r+1=11 ∧ u=15) := by
  have a := List.all_eq_true.mp calculation (r-1) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a (u/2) (List.mem_range.mpr (by omega))
  simpa only [test,show r-1+1=r by omega,show 2*(u/2)+1=u by omega,
    bound,unit,ok,decide_true,beq_self_eq_true,Bool.and_true,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using b

theorem residues (p r u t : Nat) (pos : 0<r) (small : 2*r+1≤25)
    (odd : u%2=1) (bound : u<2*(2*r+1)) (unit : Nat.gcd u (2*r+1)=1)
    (ok : passes r u=true) (mod4 : p%4=1) (inverse : p*u=1+2*(2*r+1)*t) :
    (r=1 ∧ p%12=5) ∨ (r=5 ∧ p%44=25) := by
  rcases finite r u pos small odd bound unit ok with ⟨e,rfl⟩|⟨e,rfl⟩ <;>
    rw [e] at inverse <;> omega

theorem equal_counts (d v a b δ : Nat) (big : d>25) (odd : v%2=1)
    (left : a=(v+1)/4) (right : b+δ=(v-1)/2) (gap : δ≤1)
    (cut : 3*v<d → δ=0) (eq : a=b) :
    v=1 ∨ v=3 := by
  have small : v≤7 := by omega
  have := cut (by omega)
  omega

theorem opposite_counts (d v a b δ : Nat) (big : d>25)
    (left : a=(v+1)/4) (right : b+δ=(v-1)/2)
    (eq : 2*(a+b)=d-3) :
    3*d<5*v := by omega

#print axioms residues
#print axioms equal_counts
#print axioms opposite_counts
end MoveBounds
