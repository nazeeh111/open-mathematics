import ProfileMembership

/-! A compact positive witness consists of three integer profiles
and their three multiplicities. Checking the sums never expands the
lists. A profile of multiplicity zero is allowed. -/

namespace PalletLoading.Support.Sampling.Profile
namespace Packet

structure Witness where
  A : ℕ × ℕ
  B : ℕ × ℕ
  C : ℕ × ℕ
  p : ℕ
  q : ℕ
  r : ℕ

/-- A request asks for P profiles of bounded height and vertical count.
Their total vertical count is X. The horizontal count is supplied
separately because it is unchanged by removing full layers. -/
structure Request where
  H : ℕ
  U : ℕ
  X : ℕ
  enabled : Bool

variable {H a b P X k m l q : ℕ} {w : Witness} {z : Request}

def Request.works (z : Request) (a b P k : ℕ) : Prop :=
  z.enabled=true ∧ Three.Hull z.H a b z.U P z.X k

def Request.accept (z : Request) (a b P k : ℕ) (w : Witness) : Bool :=
  z.enabled && decide (
    (w.A.1≤z.U ∧ w.A.1*b+w.A.2*a≤z.H) ∧
    (w.B.1≤z.U ∧ w.B.1*b+w.B.2*a≤z.H) ∧
    (w.C.1≤z.U ∧ w.C.1*b+w.C.2*a≤z.H) ∧
    w.p+w.q+w.r=P ∧
    w.p*w.A.1+w.q*w.B.1+w.r*w.C.1=z.X ∧
    w.p*w.A.2+w.q*w.B.2+w.r*w.C.2=k)

theorem Request.accept_iff (ha : 0<a) (hp : 0<P) :
    (∃ w, z.accept a b P k w=true) ↔ z.works a b P k := by
  simp only [Request.accept,Bool.and_eq_true,decide_eq_true_eq,Request.works]
  constructor
  · rintro ⟨w,on,va,vb,vc,total,hx,hy⟩
    refine ⟨on,Three.Mix.hull ?_⟩
    exact ⟨w.A,w.B,w.C,w.p,w.q,w.r,va,vb,vc,by simpa using total,
      by simpa using hx,by simpa using hy⟩
  · rintro ⟨on,h⟩
    obtain ⟨A,B,C,p,q,r,va,vb,vc,total,hx,hy⟩ := h.integral ha hp
    rw [mul_one] at total
    rw [one_mul] at hx hy
    exact ⟨⟨A,B,C,p,q,r⟩,on,va,vb,vc,total,hx,hy⟩

def Witness.bounded (w : Witness) (P H : ℕ) :=
  w.p≤P ∧ w.q≤P ∧ w.r≤P ∧
    w.A.1≤H ∧ w.A.2≤H ∧ w.B.1≤H ∧ w.B.2≤H ∧ w.C.1≤H ∧ w.C.2≤H

theorem Request.bounded (ha : 0<a) (hb : 0<b) (high : z.H≤H)
    (h : z.accept a b P k w=true) : w.bounded P H := by
  simp only [Request.accept,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,⟨_,va⟩,⟨_,vb⟩,⟨_,vc⟩,total,_⟩ := h
  have fits (A : ℕ × ℕ) (ok : A.1*b+A.2*a≤z.H) : A.1≤H ∧ A.2≤H := by
    have u := Nat.le_mul_of_pos_right A.1 hb
    have v := Nat.le_mul_of_pos_right A.2 ha
    omega
  have x := fits w.A va
  have y := fits w.B vb
  have z := fits w.C vc
  unfold Witness.bounded
  omega

def lower (H b P m l q : ℕ) : Request :=
  ⟨H-q*b,H-q*b,need m l q-P*q,decide (q≤H/b)⟩

def upper (H b m l q : ℕ) : Request :=
  ⟨H,q,need m (l+q) 0,decide (q≤H/b)⟩

def Request.mask (z : Request) (b : Bool) := {z with enabled := b && z.enabled}

theorem lower_iff :
    (lower H b P m l q).works a b P k ↔ LowerHull H a b P m k l q := by
  simp only [Request.works,lower,LowerHull,decide_eq_true_eq]

theorem upper_iff :
    (upper H b m l q).works a b P k ↔ UpperHull H a b P m k l q := by
  simp only [Request.works,upper,UpperHull,decide_eq_true_eq]

theorem Request.mask_iff (v : Bool) :
    (z.mask v).works a b P k ↔ v=true ∧ z.works a b P k := by
  simp only [Request.works,Request.mask,Bool.and_eq_true,and_assoc]

#print axioms Request.accept_iff
#print axioms Request.bounded
#print axioms lower_iff
#print axioms upper_iff
#print axioms Request.mask_iff
end Packet
end PalletLoading.Support.Sampling.Profile
