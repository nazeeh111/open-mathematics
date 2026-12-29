import KernelIndex

/-! A bounded pair of tile side lengths. Starting from adjacent integer
endpoints the mediant process locates a determinant-one interval. We
only need its existence here. A run-length acceleration is separate. -/

namespace PalletLoading.Waste.Farey

variable {N K A B a b l q h r : ℤ}

structure Window (N A a l q h r : ℤ) : Prop where
  qpos : 0<q
  rpos : 0<r
  qbound : q≤N
  rbound : r≤N
  det : h*q-l*r=1
  left : a*l<A*q
  right : A*r<a*h

private theorem avoids (large : N<a) (det : A*b-B*a=1)
    {q : ℤ} (pos : 0<q) (bound : q≤N) (l : ℤ) : A*q≠a*l := by
  intro e
  have factor : q=a*(l*b-B*q) := by
    calc
      q = q*(A*b-B*a) := by rw [det,mul_one]
      _ = A*q*b-a*B*q := by ring
      _ = _ := by rw [e]; ring
  have h : 0<a := by omega
  have z : 0<l*b-B*q := pos_of_mul_pos_right (by rw [← factor]; exact pos) h.le
  have step := mul_le_mul_of_nonneg_left (show 1≤l*b-B*q by omega) h.le
  rw [mul_one] at step
  omega

private theorem seek (large : N<a) (det : A*b-B*a=1)
    (w : Window N A a l q h r) (steps : ℕ) (room : N<steps+q+r) :
    ∃ l q h r, Window N A a l q h r ∧ N<q+r := by
  induction steps generalizing l q h r with
  | zero =>
    simp only [Nat.cast_zero,zero_add] at room
    exact ⟨_,_,_,_,w,room⟩
  | succ n ih =>
    rcases lt_or_ge N (q+r) with done|more
    · exact ⟨_,_,_,_,w,done⟩
    have qp := w.qpos
    have rp := w.rpos
    have nz := avoids large det (show 0<q+r by omega) more (l+h)
    rcases lt_or_gt_of_ne nz with low|high
    · have next : Window N A a l q (l+h) (q+r) :=
        ⟨qp,by omega,w.qbound,more,by linarith only [w.det],w.left,low⟩
      exact ih next (by omega)
    · have next : Window N A a (l+h) (q+r) h r :=
        ⟨by omega,rp,more,w.rbound,by linarith only [w.det],high,w.right⟩
      exact ih next (by omega)

theorem obtain_window (pos : 0<N) (large : N<a) (det : A*b-B*a=1) :
    ∃ l q h r, Window N A a l q h r ∧ N<q+r := by
  have ha : 0<a := by omega
  have low : A/a*a≤A := (Int.le_ediv_iff_mul_le ha).mp le_rfl
  have high : A<(A/a+1)*a := (Int.ediv_lt_iff_lt_mul ha).mp (by omega)
  have neq := avoids large det (by decide : (0:ℤ)<1) (by omega) (A/a)
  have start : Window N A a (A/a) 1 (A/a+1) 1 := by
    rw [mul_one] at neq
    refine ⟨by decide,by decide,pos,pos,by ring,?_,?_⟩
    · rw [mul_one,mul_comm a]
      rw [mul_comm a] at neq
      omega
    · rw [mul_one,mul_comm a]
      exact high
  exact seek large det start N.toNat (by omega)

private theorem basis (det : h*q-l*r=1) (A a : ℤ) :
    (a*h-A*r)*l+(A*q-a*l)*h=A ∧ (a*h-A*r)*q+(A*q-a*l)*r=a := by
  have u := congrArg (fun z => A*z) det
  have v := congrArg (fun z => a*z) det
  dsimp only at u v
  constructor <;> linarith only [u,v]

/-- The difference of the two endpoint evaluations determines i.
Opposite nonzero signs would force |i| at least q+r. -/
theorem Window.agree (w : Window (2*K) A a l q h r) (done : 2*K<q+r) :
    Agree K A a (l+h) (q+r) := by
  intro i t lo hi
  let e := i*l+t*q
  let f := i*h+t*r
  let x := a*h-A*r
  let y := A*q-a*l
  have px : 0<x := sub_pos.mpr w.right
  have py : 0<y := sub_pos.mpr w.left
  have posq := w.qpos
  have posr := w.rpos
  have id : q*f-r*e=i := by
    unfold f e
    have z := congrArg (fun m => i*m) w.det
    dsimp only at z
    linarith only [z]
  have same : (0≤e ∧ 0≤f) ∨ (e≤0 ∧ f≤0) := by
    by_contra bad
    rcases (show (e<0 ∧ 0<f) ∨ (0<e ∧ f<0) by omega) with h|h
    · have v := mul_le_mul_of_nonneg_left (show 1≤f by omega) posq.le
      have z := mul_le_mul_of_nonneg_left (show e≤ -1 by omega) posr.le
      rw [mul_one] at v
      rw [mul_neg_one] at z
      omega
    · have v := mul_le_mul_of_nonneg_left (show f≤ -1 by omega) posq.le
      have z := mul_le_mul_of_nonneg_left (show 1≤e by omega) posr.le
      rw [mul_neg_one] at v
      rw [mul_one] at z
      omega
  have old : i*A+t*a=x*e+y*f := by
    obtain ⟨s,d⟩ := basis w.det A a
    change x*l+y*h=A at s
    change x*q+y*r=a at d
    calc
      _ = i*(x*l+y*h)+t*(x*q+y*r) := by rw [s,d]
      _ = _ := by unfold e f; ring
  have small : i*(l+h)+t*(q+r)=e+f := by unfold e f; ring
  rw [old,small]
  rcases same with ⟨u,v⟩|⟨u,v⟩
  · exact iff_of_true (add_nonneg (mul_nonneg px.le u) (mul_nonneg py.le v)) (add_nonneg u v)
  · have s := mul_le_mul_of_nonpos_right (show 1≤x by omega) u
    have d := mul_le_mul_of_nonpos_right (show 1≤y by omega) v
    rw [one_mul] at s d
    constructor
    · omega
    · intro h
      rw [show e=0 by omega,show f=0 by omega]
      simp

private theorem Window.shrinks (w : Window (2*K) A a l q h r)
    (large : 2*K<a) (ab : a<b) (det : A*b-B*a=1) :
    q+r≤a ∧ 2*q+r≤b := by
  let x := a*h-A*r
  let y := A*q-a*l
  let u := b*h-B*r
  let v := B*q-b*l
  have px : 1≤x := sub_pos.mpr w.right
  have py : 1≤y := sub_pos.mpr w.left
  have qp := w.qpos
  have rp := w.rpos
  have bound := w.qbound
  have pa : 0<a := by omega
  have pb : 0<b := by omega
  have high : a*u=b*x+r := by
    unfold u x
    have e := congrArg (fun z => r*z) det
    dsimp only at e
    linarith only [e]
  have low : a*v=b*y-q := by
    unfold v y
    have e := congrArg (fun z => q*z) det
    dsimp only at e
    linarith only [e]
  have pu : 2≤u := by
    have s := mul_le_mul_of_nonneg_left px pb.le
    rw [mul_one] at s
    by_contra bad
    have d := mul_le_mul_of_nonneg_left (show u≤1 by omega) pa.le
    rw [mul_one] at d
    omega
  have pv : 1≤v := by
    have s := mul_le_mul_of_nonneg_left py pb.le
    rw [mul_one] at s
    exact pos_of_mul_pos_right (show 0<a*v by omega) pa.le
  have e : x*q+y*r=a := (basis w.det A a).2
  have g : u*q+v*r=b := (basis w.det B b).2
  have q1 := mul_le_mul_of_nonneg_right px qp.le
  have r1 := mul_le_mul_of_nonneg_right py rp.le
  have q2 := mul_le_mul_of_nonneg_right pu qp.le
  have r2 := mul_le_mul_of_nonneg_right pv rp.le
  rw [one_mul] at q1 r1 r2
  omega

/-- For two long sides use the first two interior fractions. For a
short first side use a congruent replacement of the second side. -/
theorem choose (hk : 0<K) (ha : 0<a) (ab : a<b) (large : 2*K<b) (det : A*b-B*a=1) :
    ∃ c d C D : ℤ, 0<c ∧ c<d ∧ 2*K<d ∧ d≤6*K ∧ c≤a ∧ d≤b ∧ (c=a ∨ 2*K<a) ∧
      C*d-D*c=1 ∧ Agree K A a C c ∧ Agree K B b D d := by
  rcases le_or_gt a (2*K) with tiny|big
  · let t := (b-(2*K+1))/a
    let d := b-t*a
    have nonneg : 0≤t := (Int.le_ediv_iff_mul_le ha).mpr (by rw [zero_mul]; omega)
    have lo := (Int.le_ediv_iff_mul_le ha).mp (le_refl t)
    have hi := (Int.ediv_lt_iff_lt_mul ha).mp (show (b-(2*K+1))/a<t+1 by omega)
    rw [add_mul,one_mul] at hi
    have h := mul_nonneg nonneg ha.le
    have new : A*d-(B-t*A)*a=1 := by unfold d; linarith only [det]
    have agree : Agree K A a A a := fun _ _ _ _ => Iff.rfl
    have u : 2*K<d := by unfold d; omega
    refine ⟨a,d,A,B-t*A,ha,by omega,u,?_,le_rfl,?_,Or.inl rfl,new,agree,
      agree.adjacent ha ha large u det new⟩ <;> unfold d <;> omega
  · obtain ⟨l,q,h,r,w,done⟩ := obtain_window (by omega : 0<2*K) big det
    have qp := w.qpos
    have rp := w.rpos
    have u := w.qbound
    have v := w.rbound
    have new : (l+h)*(2*q+r)-(2*l+h)*(q+r)=1 := by linarith only [w.det]
    have shr := w.shrinks big ab det
    have agree := w.agree done
    exact ⟨q+r,2*q+r,l+h,2*l+h,by omega,by omega,by omega,by omega,
      shr.1,shr.2,Or.inr big,new,agree,agree.adjacent ha (by omega) large (by omega) det new⟩

#print axioms obtain_window
#print axioms Window.agree
#print axioms choose
end PalletLoading.Waste.Farey
