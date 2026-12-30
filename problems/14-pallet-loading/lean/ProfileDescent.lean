import ProfileResidues

/-! Integer decomposition in a lattice triangle. A simultaneous
residue calculation produces a new lattice point T inside the
triangle. Pivoting from one vertex to T decreases the denominator.
Only the two strip inequalities enter the validity check. -/

namespace PalletLoading.Support.Sampling.Profile.Three

def Valid (H a b U : ℕ) (A : ℕ × ℕ) : Prop :=
  A.1≤U ∧ A.1*b+A.2*a≤H

/-- P profiles with totals X,Y. The three multiplicities have
a common denominator D. -/
def Mix (H a b U P X Y D : ℕ) : Prop :=
  ∃ (A B C : ℕ × ℕ) (p q r : ℕ),
    Valid H a b U A ∧ Valid H a b U B ∧ Valid H a b U C ∧
    p+q+r=P*D ∧
    p*A.1+q*B.1+r*C.1=D*X ∧
    p*A.2+q*B.2+r*C.2=D*Y

variable {H a b U P X Y D p q r α β γ : ℕ} {s : ℤ} {A B C : ℕ × ℕ}

private theorem weighted (hd : 0<D) (va : Valid H a b U A)
    (vb : Valid H a b U B) (vc : Valid H a b U C) (sum : α+β+γ=D)
    (hx : α*A.1+β*B.1+γ*C.1=D*X) (hy : α*A.2+β*B.2+γ*C.2=D*Y) :
    Valid H a b U (X,Y) := by
  constructor
  · change X≤U
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [hx,congrArg (fun i => i*U) sum,
      Nat.mul_le_mul_left α va.1,Nat.mul_le_mul_left β vb.1,Nat.mul_le_mul_left γ vc.1]
  · change X*b+Y*a≤H
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [congrArg (fun i => i*b) hx,congrArg (fun i => i*a) hy,
      congrArg (fun i => i*H) sum,Nat.mul_le_mul_left α va.2,
      Nat.mul_le_mul_left β vb.2,Nat.mul_le_mul_left γ vc.2]

private theorem update {x y z w i j : ℕ}
    (hd : 0<D) (e : D*i+p*β=q*α) (f : D*j+p*γ=r*α)
    (old : p*x+q*y+r*z=D*X) (avg : α*x+β*y+γ*z=D*w) :
    p*w+i*y+j*z=α*X := by
  apply Nat.eq_of_mul_eq_mul_left hd
  linarith only [congrArg (fun t => t*y) e,congrArg (fun t => t*z) f,
    congrArg (fun t => t*α) old,congrArg (fun t => t*p) avg]

private theorem step (hd : 0<D) (va : Valid H a b U A)
    (vb : Valid H a b U B) (vc : Valid H a b U C) (total : p+q+r=P*D)
    (hx : p*A.1+q*B.1+r*C.1=D*X) (hy : p*A.2+q*B.2+r*C.2=D*Y)
    (sa : Aligned D p α s) (sb : Aligned D q β s) (sc : Aligned D r γ s)
    (sum : α+β+γ=D) (best : Best p q r α β γ) : Mix H a b U P X Y α := by
  obtain ⟨x,ex⟩ := aligned_sum sa sb sc hx
  obtain ⟨y,ey⟩ := aligned_sum sa sb sc hy
  obtain ⟨i,e⟩ := eliminate sa sb best.2.1
  obtain ⟨j,f⟩ := eliminate sa sc best.2.2
  refine ⟨(x,y),B,C,p,i,j,weighted hd va vb vc sum ex ey,vb,vc,?_,
    update hd e f hx ex,update hd e f hy ey⟩
  apply Nat.eq_of_mul_eq_mul_left hd
  linarith only [e,f,congrArg (fun t => t*p) sum,congrArg (fun t => t*α) total]

/-- If a rational combination of three admissible profiles has integer
mass and integer totals, some three profiles have integer multiplicities
with exactly the same mass and totals. -/
theorem Mix.integral (hd : 0<D) (old : Mix H a b U P X Y D) : Mix H a b U P X Y 1 := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    obtain ⟨A,B,C,p,q,r,va,vb,vc,total,hx,hy⟩ := old
    rcases residues hd total with done|⟨α,β,γ,s,ea,eb,ec,sum,sa,sb,sc⟩
    · obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := done
      refine ⟨A,B,C,x,y,z,va,vb,vc,?_,?_,?_⟩
      · apply Nat.eq_of_mul_eq_mul_left hd
        linarith only [total]
      · apply Nat.eq_of_mul_eq_mul_left hd
        linarith only [hx]
      · apply Nat.eq_of_mul_eq_mul_left hd
        linarith only [hy]
    rcases pivot p q r (show 0<α+β+γ by omega) with m|m|m
    · exact ih α ea m.1 (step hd va vb vc total hx hy sa sb sc sum m)
    · apply ih β eb m.1
      exact step hd vb vc va (by omega) (by omega) (by omega) sb sc sa (by omega) m
    · apply ih γ ec m.1
      exact step hd vc va vb (by omega) (by omega) (by omega) sc sa sb (by omega) m

#print axioms Mix.integral
end PalletLoading.Support.Sampling.Profile.Three
