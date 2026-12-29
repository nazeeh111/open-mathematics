import KernelIndex
import KernelTransport
import KernelVacancy

/-! Lift the two interpolants to one signed coordinate. No monotonicity
between unrelated positions is required. The determinant identities
force both tile intervals to have valid image lengths. -/

namespace PalletLoading.Waste
open Lines Signed

variable {a b c d K W H L M n t : ℕ} {A B C D : ℤ} {u v : ℤ → ℤ}

structure Link (K a b c d : ℕ) (A B C D : ℤ) : Prop where
  ha : 0<a
  hb : 0<b
  hc : 0<c
  hd : 0<d
  det : A*b-B*a=1
  target : C*d-D*c=1
  first : Agree K A a C c
  second : Agree K B b D d

theorem Link.symm (p : Link K a b c d A B C D) : Link K c d a b C D A B :=
  ⟨p.hc,p.hd,p.ha,p.hb,p.target,p.det,p.first.symm,p.second.symm⟩

def coordinate (c d : ℕ) (A B : ℤ) (u v : ℤ → ℤ) (x : ℕ) : ℤ :=
  d*u (x*A) - c*v (x*B)

private theorem multiple {x r : ℤ} (m : ℕ) (h : 0≤r) (e : x=m*r) :
    0≤x ∧ m∣x.toNat := by
  subst x
  refine ⟨mul_nonneg (by omega) h,r.toNat,?_⟩
  apply (Nat.cast_inj (R:=ℤ)).mp
  rw [Int.toNat_of_nonneg (mul_nonneg (by omega : (0:ℤ)≤m) h),Nat.cast_mul,
    Int.toNat_of_nonneg h]

theorem Link.safe (p : Link K a b c d A B C D)
    (f : IndexMap K A a C c u) (g : IndexMap K B b D d v) :
    Waste.Safe a b c d (coordinate c d A B u v) := by
  have first : ∀ x : ℕ, ((x:ℤ)+a)*A=x*A+A*a := by intro x; ring
  have second : ∀ x : ℕ, ((x:ℤ)+b)*B=x*B+B*b := by intro x; ring
  have first' : ∀ x : ℕ, ((x:ℤ)+a)*B=x*B-1+A*b := by
    intro x
    linarith only [p.det]
  have second' : ∀ x : ℕ, ((x:ℤ)+b)*A=x*A+1+B*a := by
    intro x
    linarith only [p.det]
  constructor
  · have z := f.mark 0 (by omega) (by omega)
    have y := g.mark 0 (by omega) (by omega)
    simp only [zero_mul] at z y
    simp [coordinate,z,y]
  · intro x
    have h := sub_nonneg.mpr (g.mono (show (x:ℤ)*B-1≤x*B by omega))
    refine multiple c h ?_
    unfold change coordinate
    rw [Nat.cast_add,first,first',f.period,g.period]
    ring
  · intro x
    have h := sub_nonneg.mpr (f.mono (show (x:ℤ)*A≤x*A+1 by omega))
    refine multiple d h ?_
    unfold change coordinate
    rw [Nat.cast_add,second',second,f.period,g.period]
    ring

private theorem unit_step {x m : ℕ} {P Q : ℤ} {h : ℤ → ℤ}
    (f : IndexMap K P m Q c h) (clean : Neighbor K m x) :
    h (((x:ℤ)+1)*P)=h (x*P)+Q := by
  obtain ⟨i,t,lo,hi,e⟩ := clean
  rw [e,show (i+t*m+1)*P=(i+1)*P+t*P*m by ring,
      show (i+t*m)*P=i*P+t*P*m by ring,f.period,f.period,
      f.mark (i+1) (by omega) (by omega),f.mark i lo hi.le]
  ring

theorem Link.vacancy (p : Link K a b c d A B C D)
    (f : IndexMap K A a C c u) (g : IndexMap K B b D d v)
    {x : ℕ} (hx : Neighbor K a x) (hy : Neighbor K b x) :
    jump (coordinate c d A B u v) x=1 := by
  unfold jump coordinate
  rw [Nat.cast_add,Nat.cast_one,unit_step f hx,unit_step g hy]
  linarith only [p.target]

/-- A coordinate is recorded by two signed residues and one period
index. This definition is symmetric in the two pairs of sides. -/
def pair (a b : ℕ) (A : ℤ) (i j t : ℤ) := j+b*((i-j)*A+t*a)

def Moves (K a b c d : ℕ) (A C : ℤ) (X Y : ℕ) : Prop :=
  ∃ i j t : ℤ, -(K:ℤ)≤i ∧ i≤K ∧ -(K:ℤ)≤j ∧ j≤K ∧
    (X:ℤ)=pair a b A i j t ∧ (Y:ℤ)=pair c d C i j t

theorem Moves.symm (h : Moves K a b c d A C W L) : Moves K c d a b C A L W := by
  obtain ⟨i,j,t,lo,hi,bg,sm,x,y⟩ := h
  exact ⟨i,j,t,lo,hi,bg,sm,y,x⟩

theorem pair_other (det : A*b-B*a=1) (i j t : ℤ) :
    pair a b A i j t=i+a*((i-j)*B+t*b) := by
  unfold pair
  have g := congrArg (fun x => (i-j)*x) det
  dsimp only at g
  linarith only [g]

theorem Link.coord (p : Link K a b c d A B C D)
    (f : IndexMap K A a C c u) (g : IndexMap K B b D d v)
    (h : Moves K a b c d A C W L) : coordinate c d A B u v W=L := by
  obtain ⟨i,j,t,lo,hi,bg,sm,x,y⟩ := h
  have q := x.trans (pair_other p.det i j t)
  have s : (W:ℤ)*A=i*A+((i-j)*B+t*b)*A*a := by rw [q]; ring
  have r : (W:ℤ)*B=j*B+((i-j)*A+t*a)*B*b := by rw [x]; unfold pair; ring
  unfold coordinate
  rw [s,r,f.period,g.period,f.mark i lo hi,g.mark j bg sm,y]
  unfold pair
  have m := congrArg (fun z : ℤ => t*c*d*z) p.det
  have l := congrArg (fun z : ℤ => j*z) p.target
  dsimp only at m l
  linarith only [m,l]

/-- A packing, after floor normalization, is sent to at most one
rectangular array per original tile. No computation on the positions
is required to use this theorem as a bidirectional decision reduction. -/
theorem Link.transfer (p : Link K a b c d A B C D) (hk : 0<K)
    (width : Moves K a b c d A C W L) (height : Moves K a b c d A C H M)
    (area : W*H=n*(a*b)+K) (target : L*M=t*(c*d)+K)
    (h : RealPacks W H a b n) : RealPacks L M c d t := by
  obtain ⟨Z,ok⟩ := integer_boxes h
  obtain ⟨u,f⟩ := interpolate (by omega) (by have := p.ha; omega)
    (by have := p.hc; omega) p.first
  obtain ⟨v,g⟩ := interpolate (by omega) (by have := p.hb; omega)
    (by have := p.hd; omega) p.second
  refine transport ok area (p.safe f g) (p.safe f g) (p.coord f g width)
    (p.coord f g height) ?_ p.hc p.hd target
  intro z hz
  have hx := near_missing ok p.ha hk (Or.inl rfl) area z hz
  have hy := near_missing ok p.hb hk (Or.inr rfl) area z hz
  exact ⟨p.vacancy f g hx.1 hy.1,p.vacancy f g hx.2 hy.2⟩

theorem Link.equivalent (p : Link K a b c d A B C D) (hk : 0<K)
    (width : Moves K a b c d A C W L) (height : Moves K a b c d A C H M)
    (area : W*H=n*(a*b)+K) (target : L*M=t*(c*d)+K) :
    RealPacks W H a b n ↔ RealPacks L M c d t :=
  ⟨p.transfer hk width height area target,
    p.symm.transfer hk width.symm height.symm target area⟩

#print axioms Link.safe
#print axioms Link.vacancy
#print axioms Link.coord
#print axioms Link.transfer
#print axioms Link.equivalent
end PalletLoading.Waste
