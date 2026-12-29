import KernelGap
import KernelPeriod

/-! A constant-size record for the side reduction. Four signed wall
labels and the four entries of an interval determine the new instance.
All eight integers have magnitude at most 2K. The checker recovers the
two period indices by division. -/

namespace PalletLoading.Waste
open Lines

structure Board where
  W : ℕ
  H : ℕ
  a : ℕ
  b : ℕ
  n : ℕ
  deriving Repr, DecidableEq

def Board.Fits (P : Board) := RealPacks P.W P.H P.a P.b P.n

def Board.Ok (P : Board) (K : ℕ) : Prop :=
  0<P.W ∧ 0<P.H ∧ 0<P.a ∧ P.a≤P.b ∧ Nat.Coprime P.a P.b ∧ 0<P.n ∧
  P.W*P.H=P.n*(P.a*P.b)+K

structure Axis where
  i : ℤ
  j : ℤ
  deriving Repr, DecidableEq

def Axis.index (x : Axis) (a b W : ℕ) : ℤ :=
  ((W:ℤ)-x.j-b*((x.i-x.j)*inv a b))/(a*(b:ℤ))

def Axis.image (x : Axis) (a b W : ℕ) (t : Target) : ℤ :=
  pair t.c t.d t.C x.i x.j (x.index a b W)

def Axis.Small (x : Axis) (K : ℕ) : Prop :=
  -(K:ℤ)≤x.i ∧ x.i≤K ∧ -(K:ℤ)≤x.j ∧ x.j≤K

def Axis.Valid (x : Axis) (a b W K : ℕ) (t : Target) : Prop :=
  x.Small K ∧ (W:ℤ)=pair a b (inv a b) x.i x.j (x.index a b W) ∧ 0≤x.image a b W t

instance (x : Axis) (a b W K : ℕ) (t : Target) : Decidable (x.Valid a b W K t) := by
  unfold Axis.Valid Axis.Small
  infer_instance

variable {a b K W L : ℕ} {t : Target} {x : Axis}

theorem Axis.move (h : x.Valid a b W K t) :
    Moves K a b t.c t.d (inv a b) t.C W (x.image a b W t).toNat :=
  ⟨x.i,x.j,x.index a b W,h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2.1,
    Int.toNat_of_nonneg h.2.2⟩

theorem Axis.of_move (ha : 0<a) (hb : 0<b)
    (h : Moves K a b t.c t.d (inv a b) t.C W L) :
    ∃ x : Axis, x.Valid a b W K t ∧ (x.image a b W t).toNat=L := by
  obtain ⟨i,j,s,lo,hi,bg,sm,e,f⟩ := h
  let x : Axis := ⟨i,j⟩
  have index : x.index a b W=s := by
    have pos : 0<(a:ℤ)*b := mul_pos (by omega) (by omega)
    change ((W:ℤ)-j-b*((i-j)*inv a b))/(a*(b:ℤ))=s
    have eq : (W:ℤ)-j-b*((i-j)*inv a b)=s*(a*(b:ℤ)) := by
      rw [e]
      unfold pair
      ring
    rw [eq,Int.mul_ediv_cancel _ pos.ne']
  have image : x.image a b W t=L := by unfold Axis.image; rw [index]; exact f.symm
  exact ⟨x,⟨⟨lo,hi,bg,sm⟩,by rw [index]; exact e,by omega⟩,by rw [image,Int.toNat_natCast]⟩

structure Plan where
  gap : Gap
  x : Axis
  y : Axis
  deriving Repr, DecidableEq

def Plan.result (p : Plan) (P : Board) (K : ℕ) : Board :=
  if P.b≤2*K then P else
  let t := p.gap.target K P.a P.b
  let L := (p.x.image P.a P.b P.W t).toNat
  let M := (p.y.image P.a P.b P.H t).toNat
  ⟨L,M,t.c,t.d,(L*M-K)/(t.c*t.d)⟩

def Plan.Valid (p : Plan) (P : Board) (K : ℕ) : Prop :=
  p.gap.Valid K P.a P.b ∧ p.x.Small K ∧ p.y.Small K ∧
  (P.b≤2*K ∨
    let t := p.gap.target K P.a P.b
    let Q := p.result P K
    p.x.Valid P.a P.b P.W K t ∧ p.y.Valid P.a P.b P.H K t ∧
    0<Q.W ∧ 0<Q.H ∧ 0<Q.n ∧ Q.W*Q.H=Q.n*(Q.a*Q.b)+K)

instance (p : Plan) (P : Board) (K : ℕ) : Decidable (p.Valid P K) := by
  unfold Plan.Valid
  dsimp only
  unfold Axis.Small
  infer_instance

variable {P : Board} {p : Plan}

private theorem primitive {c d : ℕ} {C D : ℤ} (h : C*d-D*c=1) : Nat.Coprime c d := by
  have x : ((Nat.gcd c d:ℕ):ℤ)∣(c:ℤ) := by exact_mod_cast Nat.gcd_dvd_left c d
  have y : ((Nat.gcd c d:ℕ):ℤ)∣(d:ℤ) := by exact_mod_cast Nat.gcd_dvd_right c d
  have g := dvd_sub (dvd_mul_of_dvd_right y C) (dvd_mul_of_dvd_right x D)
  rw [h] at g
  exact Nat.dvd_one.mp (by exact_mod_cast g)

/-- Every plan that passes the arithmetic checks gives a two-way
reduction and preserves the period count of both walls. -/
theorem Plan.spec (hk : 0<K) (h : P.Ok K) (pass : p.Valid P K) :
    let Q := p.result P K
    Q.Ok K ∧ Q.b≤6*K ∧ P.W/(P.a*P.b)=Q.W/(Q.a*Q.b) ∧
      P.H/(P.a*P.b)=Q.H/(Q.a*Q.b) ∧ (P.Fits ↔ Q.Fits) := by
  rcases le_or_gt P.b (2*K) with small|big
  · simp only [result,if_pos small]
    exact ⟨h,by omega,trivial,trivial,trivial⟩
  obtain ⟨_,_,ha,ab,cop,_,area⟩ := h
  obtain ⟨ok,_,_,other⟩ := pass
  obtain ⟨x,y,lp,mp,tp,e⟩ := other.resolve_left (not_le.mpr big)
  obtain ⟨link,lt,lo,hi,_⟩ := Gap.link ha big cop ok
  rw [result,if_neg (not_le.mpr big)] at lp mp tp e ⊢
  dsimp only at lp mp tp e ⊢
  exact ⟨⟨lp,mp,link.hc,lt.le,primitive link.target,tp,e⟩,hi,
    link.periods big lo (Axis.move x),link.periods big lo (Axis.move y),
    link.equivalent hk (Axis.move x) (Axis.move y) area e⟩

/-- The plan can be certified with eight integers of magnitude at most
2K. The two assumed inequalities are necessary for every real packing. -/
theorem exists_plan (hk : 0<K) (h : P.Ok K)
    (first : bar P.W P.H P.a≤K) (second : bar P.W P.H P.b≤K) :
    ∃ p : Plan, p.Valid P K := by
  obtain ⟨_,_,ha,ab,cop,hn,area⟩ := h
  obtain ⟨gap,valid⟩ := valid_gap hk cop
  rcases le_or_gt P.b (2*K) with small|big
  · have z : Axis.Small ⟨0,0⟩ K := by unfold Axis.Small; dsimp; omega
    exact ⟨⟨gap,⟨0,0⟩,⟨0,0⟩⟩,valid,z,z,Or.inl small⟩
  obtain ⟨link,_,lo,_,keep⟩ := Gap.link ha big cop valid
  obtain ⟨L,M,t,lp,mp,tp,width,height,target⟩ :=
    link.walls big lo keep hk hn area first second
  obtain ⟨x,hx,ex⟩ := Axis.of_move (t:=gap.target K P.a P.b) ha (by omega) width
  obtain ⟨y,hy,ey⟩ := Axis.of_move (t:=gap.target K P.a P.b) ha (by omega) height
  let param := gap.target K P.a P.b
  have size : (L*M-K)/(param.c*param.d)=t := by
    rw [target,Nat.add_sub_cancel]
    exact Nat.mul_div_cancel _ (Nat.mul_pos link.hc link.hd)
  refine ⟨⟨gap,x,y⟩,valid,hx.1,hy.1,Or.inr ⟨hx,hy,?_⟩⟩
  simp only [Plan.result,if_neg (not_le.mpr big),ex,ey]
  change 0<L ∧ 0<M ∧ 0<(L*M-K)/(param.c*param.d) ∧
    L*M=(L*M-K)/(param.c*param.d)*(param.c*param.d)+K
  rw [size]
  exact ⟨lp,mp,tp,target⟩

theorem plan_iff (hk : 0<K) (h : P.Ok K) :
    P.Fits ↔ ∃ p : Plan, p.Valid P K ∧ (p.result P K).Fits := by
  constructor
  · intro f
    have ha := h.2.2.1
    have hb := ha.trans_le h.2.2.2.1
    have area := h.2.2.2.2.2.2
    obtain ⟨p,ok⟩ := exists_plan hk h (bar_lower f area (Or.inl rfl) ha)
      (bar_lower f area (Or.inr rfl) hb)
    exact ⟨p,ok,((p.spec hk h ok).2.2.2.2).mp f⟩
  · rintro ⟨p,ok,f⟩
    exact ((p.spec hk h ok).2.2.2.2).mpr f

#print axioms Axis.move
#print axioms Axis.of_move
#print axioms Plan.spec
#print axioms exists_plan
#print axioms plan_iff
end PalletLoading.Waste
