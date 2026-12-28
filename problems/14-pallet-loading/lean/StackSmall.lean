import StackMeeting

/-! Rounding at a point of intersection. These inequalities use the
unrounded location i*n/x, so equality and endpoint cases are included. -/
namespace PalletLoading.Staggered.Stacks.Meet
namespace Estimates

variable {x h n d L i j p D U R S C : ℤ}

structure Alignment (x h n d L i j p D U R S C : ℤ) : Prop where
  xp : 0<x
  np : 0<n
  hd : h<d
  supply : n*(d-1)≤L
  high : 0≤L
  rp : 0≤R
  cp : 0≤C
  pl : p*n≤j*x*R
  ph : j*x*R<(p+1)*n
  dl : D*n≤j*L
  dh : j*L<(D+d)*n
  ul : U*x≤i*L
  uh : i*L<(U+h)*x
  sl : i*n*C≤S*x
  sh : (S-1)*x<i*n*C

variable (z : Alignment x h n d L i j p D U R S C)
include z

theorem Alignment.early (loc : j*x≤i*n) :
    p≤i*R ∧ j*C≤S ∧ D<U+d ∧ ((j+1)*x≤i*n → D≤U) := by
  have pos := mul_pos z.np z.xp
  have dl := mul_le_mul_of_nonneg_right z.dl z.xp.le
  have uh := mul_lt_mul_of_pos_right z.uh z.np
  have a := mul_le_mul_of_nonneg_right loc z.high
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ z.np
    have := mul_le_mul_of_nonneg_right loc z.rp
    nlinarith only [this,z.pl]
  · apply le_of_mul_le_mul_right _ z.xp
    have := mul_le_mul_of_nonneg_right loc z.cp
    nlinarith only [this,z.sl]
  · have hh := z.hd
    apply lt_of_lt_of_le _ (show U+h ≤ U+d by omega)
    apply lt_of_mul_lt_mul_right _ pos.le
    nlinarith only [dl,uh,a]
  · intro far
    have space := mul_le_mul_of_nonneg_right far z.high
    have hroom : n*h≤L := (mul_le_mul_of_nonneg_left (show h≤d-1 by have := z.hd;omega)
      z.np.le).trans z.supply
    have use := mul_le_mul_of_nonneg_right hroom z.xp.le
    apply le_of_mul_le_mul_right _ pos
    nlinarith only [dl,uh,space,use]

theorem Alignment.late (loc : i*n<j*x) :
    i*R≤p ∧ S≤j*C ∧ U<D+d ∧ (i*n<(j-1)*x → U≤D) := by
  have pos := mul_pos z.np z.xp
  have dh := mul_lt_mul_of_pos_right z.dh z.xp
  have ul := mul_le_mul_of_nonneg_right z.ul z.np.le
  have a := mul_le_mul_of_nonneg_right loc.le z.high
  refine ⟨?_,?_,?_,?_⟩
  · have ineq : i*R<p+1 := by
      apply lt_of_mul_lt_mul_right _ z.np.le
      have := mul_le_mul_of_nonneg_right loc.le z.rp
      nlinarith only [this,z.ph]
    omega
  · have ineq : S-1<j*C := by
      apply lt_of_mul_lt_mul_right _ z.xp.le
      have := mul_le_mul_of_nonneg_right loc.le z.cp
      nlinarith only [this,z.sh]
    omega
  · apply lt_of_mul_lt_mul_right _ pos.le
    nlinarith only [dh,ul,a]
  · intro far
    have space := mul_le_mul_of_nonneg_right far.le z.high
    have use := mul_le_mul_of_nonneg_right z.supply z.xp.le
    have one : U<D+1 := by
      apply lt_of_mul_lt_mul_right _ pos.le
      nlinarith only [dh,ul,space,use]
    omega

end Estimates
#print axioms Estimates.Alignment.early
#print axioms Estimates.Alignment.late
end PalletLoading.Staggered.Stacks.Meet

/-! The two one-dimensional roundings for the smaller counts. -/
namespace PalletLoading.Staggered.Stacks.Meet.Estimates

def positions (A E n j : ℤ) := j*A+j*E/n
def levels (d E n j : ℤ) := d*(j*E/n)-j
def usage (w h q x i : ℤ) := i*w+h*(i*q/x)
def totals (Z q x i : ℤ) := i*Z-i*q/x

structure Ratios (x h n d L A E w q Z R C : ℤ) : Prop where
  xp : 0<x
  np : 0<n
  hp : 0<h
  hd : h<d
  big : n≤E
  rp : 0<R
  cp : 0<C
  ap : 0<A
  off : 0≤w
  extra : 0≤q
  pEnd : n*A+E=x*R
  dEnd : d*E-n=L
  uEnd : x*w+h*q=L
  sEnd : x*Z-q=n*C
  col : d*A+1=h*C
  row : d*R-w=h*Z

variable {x h n d L A E w q Z R C i j : ℤ}

theorem floor_bounds (xp : 0<x) (v : ℤ) :
    v/x*x≤v ∧ v<(v/x+1)*x := by
  have e := Int.ediv_add_emod v x
  have lo := Int.emod_nonneg v xp.ne'
  have hi := Int.emod_lt_of_pos v xp
  rw [add_mul,mul_comm (v/x),one_mul]
  omega

namespace Ratios
variable (r : Ratios x h n d L A E w q Z R C)
include r

theorem column (j : ℤ) : d*positions A E n j-levels d E n j=h*(j*C) := by
  have e := congrArg (fun z => j*z) r.col
  dsimp only at e
  unfold positions levels
  nlinarith only [e]

theorem line (i : ℤ) : d*(i*R)-usage w h q x i=h*totals Z q x i := by
  have e := congrArg (fun z => i*z) r.row
  dsimp only at e
  unfold usage totals
  nlinarith only [e]

theorem columns (j : ℤ) :
    positions A E n j ≤ positions A E n (j+1) ∧ levels d E n j ≤ levels d E n (j+1) := by
  have f : j*E/n+1 ≤ (j+1)*E/n := by
    by_contra! bad
    have q := mul_le_mul_of_nonneg_right (show (j+1)*E/n+1≤j*E/n+1 by omega) r.np.le
    obtain ⟨u,_⟩ := floor_bounds r.np (j*E)
    obtain ⟨_,v⟩ := floor_bounds r.np ((j+1)*E)
    nlinarith only [u,v,r.big,q]
  have a := r.ap
  have dh := r.hd
  have hp := r.hp
  have le := mul_le_mul_of_nonneg_left f (show 0≤d by omega)
  rw [mul_add,mul_one] at le
  unfold positions levels
  rw [add_mul j 1 A,one_mul]
  omega

theorem rows (le : i≤j) : usage w h q x i≤usage w h q x j := by
  have f : i*q/x≤j*q/x := by
    by_contra! bad
    have z := mul_le_mul_of_nonneg_right (show j*q/x+1≤i*q/x by omega) r.xp.le
    obtain ⟨u,_⟩ := floor_bounds r.xp (i*q)
    obtain ⟨_,v⟩ := floor_bounds r.xp (j*q)
    have c := mul_le_mul_of_nonneg_right le r.extra
    omega
  exact add_le_add (mul_le_mul_of_nonneg_right le r.off) (mul_le_mul_of_nonneg_left f r.hp.le)

theorem atPoint (i j : ℤ) :
    Alignment x h n d L i j (positions A E n j) (levels d E n j)
      (usage w h q x i) R (totals Z q x i) C := by
  have hd := r.hd
  have hp := r.hp
  have dp : 0<d := by omega
  have dn := mul_le_mul_of_nonneg_left r.big dp.le
  have np := r.np
  have positive : 0≤n*(d-1) := mul_nonneg np.le (by omega)
  have bound : n*(d-1)≤L := by nlinarith only [r.dEnd,dn]
  obtain ⟨p1,p2⟩ := floor_bounds np (j*E)
  obtain ⟨q1,q2⟩ := floor_bounds r.xp (i*q)
  have p3 := mul_le_mul_of_nonneg_left p1 dp.le
  have p4 := mul_lt_mul_of_pos_left p2 dp
  have q3 := mul_le_mul_of_nonneg_left q1 hp.le
  have q4 := mul_lt_mul_of_pos_left q2 hp
  have pa := congrArg (fun z => j*z) r.pEnd
  have da := congrArg (fun z => j*z) r.dEnd
  have ua := congrArg (fun z => i*z) r.uEnd
  have sa := congrArg (fun z => i*z) r.sEnd
  dsimp only at pa da ua sa
  refine ⟨r.xp,np,hd,bound,positive.trans bound,r.rp.le,r.cp.le,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold positions
    nlinarith only [pa,p1]
  · unfold positions
    nlinarith only [pa,p2]
  · unfold levels
    nlinarith only [da,p3]
  · unfold levels
    nlinarith only [da,p4]
  · unfold usage
    nlinarith only [ua,q3]
  · unfold usage
    nlinarith only [ua,q4]
  · unfold totals
    nlinarith only [sa,q1]
  · unfold totals
    nlinarith only [sa,q2]

end Ratios
#print axioms Ratios.atPoint
#print axioms Ratios.columns
#print axioms Ratios.rows
end PalletLoading.Staggered.Stacks.Meet.Estimates

/-! The physical lengths give the auxiliary ratios, including their
integrality and the sign of both surplus counts. -/
namespace PalletLoading.Staggered.Stacks.Meet
open Estimates
variable {a b h d x t n K E : ℕ}

theorem ratios (r : Request a b h d x t K n E) (np : 0<n) (big : n≤E) :
    ∃ L A w q Z R C : ℤ, Ratios x h n d L A E w q Z R C ∧
      (t:ℤ)=h*(n:ℤ)+R ∧ (b:ℤ)=d*(x:ℤ)+C := by
  obtain ⟨u,_,v,wt,loss⟩ := r.slack
  let R : ℤ := t-h*(n:ℤ)
  let C : ℤ := b-d*(x:ℤ)
  let L : ℤ := d*(E:ℤ)-n
  let A : ℤ := a-h*(x:ℤ)
  let Z : ℤ := ((t*b/a:ℕ):ℤ)-d*(n:ℤ)
  have side : (h:ℤ)*b=d*(a:ℤ)+1 := by exact_mod_cast r.side
  have xt : (x:ℤ)*t=n*(a:ℤ)+E := by exact_mod_cast r.eqn
  have sl : (E:ℤ)*d=n+x*(u:ℤ)+h*(v:ℤ) := by exact_mod_cast loss
  have off : (t:ℤ)*d=h*((t*b/a:ℕ):ℤ)+u := by exact_mod_cast wt
  have xp : (0:ℤ)<x := by exact_mod_cast r.pos
  have ns : (0:ℤ)<n := by exact_mod_cast np
  have hp := r.hp
  have hd := r.hd
  have ap : 0<A := sub_pos.mpr (by exact_mod_cast r.room)
  have hh : (0:ℤ)<h := by omega
  have cb : (d:ℤ)*A+1=h*C := by
    unfold A C
    nlinarith only [side]
  have eq : (n:ℤ)*A+E=x*R := by
    unfold A R
    nlinarith only [xt]
  have ep : (0:ℤ)<E := by omega
  have rp : 0<R := by
    apply pos_of_mul_pos_right _ xp.le
    rw [←eq]
    exact add_pos (mul_pos ns ap) ep
  have cp : 0<C := by
    apply pos_of_mul_pos_right _ hh.le
    rw [←cb]
    exact add_pos (mul_pos (by omega) ap) one_pos
  have row : (d:ℤ)*R-u=h*Z := by
    unfold R Z
    nlinarith only [off]
  have eu : (x:ℤ)*u+h*(v:ℤ)=L := by
    unfold L
    nlinarith only [sl]
  have last : (x:ℤ)*Z-v=n*C := by
    apply mul_left_cancel₀ hh.ne'
    calc
      _ = x*((h:ℤ)*Z)-h*(v:ℤ) := by ring
      _ = d*((x:ℤ)*R)-((x:ℤ)*u+h*(v:ℤ)) := by rw [←row];ring
      _ = n*((d:ℤ)*A+1) := by rw [←eq,eu];unfold L;ring
      _ = _ := by rw [cb];ring
  refine ⟨L,A,u,v,Z,R,C,
    ⟨xp,ns,hh,by omega,by omega,rp,cp,ap,by omega,by omega,eq,rfl,eu,last,cb,row⟩,?_,?_⟩
  · unfold R;omega
  · unfold C;omega

#print axioms ratios
end PalletLoading.Staggered.Stacks.Meet

/-! Terminal counts all equal to b. -/
namespace PalletLoading.Staggered.Stacks.Meet
open Estimates
variable {a b h d x t n K E : ℕ}

theorem inputs (r : Request a b h d x t K n E) (np : 0<n) (big : n≤E) :
    ∃ R C P D U S, Prefix a b h d x t n K R C P D U S := by
  obtain ⟨L,A,w,q,Z,R,C,y,tc,bc⟩ := ratios r np big
  let P (j : ℕ) := positions A E n j
  let D (j : ℕ) := levels d E n j
  let U (i : ℕ) := usage w h q x i
  let S (i : ℕ) := totals Z q x i
  have hp := r.hp
  have u1 : (n:ℤ)*E/n=E := Int.mul_ediv_cancel_left _ y.np.ne'
  have u2 : (x:ℤ)*q/x=q := Int.mul_ediv_cancel_left _ y.xp.ne'
  refine ⟨R,C,P,D,U,S,r.side,r.ap,r.ap.trans r.ab,⟨by omega,r.hd⟩,r.pos,np,
    r.periods,(Nat.mul_le_mul_left h r.short.le).trans r.room.le,
    y.cp,y.rp,tc,bc,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ _ => y.column _,
    fun _ _ => y.line _,?_,?_⟩
  · simp [P,positions]
  · simp only [P,positions,u1,y.pEnd]
  · simp [D,levels]
  · simp [U,usage]
  · simp only [U,D,levels,usage,u1,u2,y.uEnd,y.dEnd]
  · simp [S,totals]
  · intro j _
    dsimp only [P]
    push_cast
    exact (y.columns j).1
  · intro j _
    dsimp only [D]
    push_cast
    exact (y.columns j).2
  · intro i l le _
    exact y.rows (by omega)
  · intro i _ j _ cut
    obtain ⟨one,two,three,four⟩ := (y.atPoint i j).early (by
      exact_mod_cast (Nat.le_div_iff_mul_le r.pos).mp cut)
    refine ⟨one,two,three,?_⟩
    intro far
    apply four
    exact_mod_cast (Nat.le_div_iff_mul_le r.pos).mp (show j+1≤i*n/x from far)
  · intro i _ j _ cut
    obtain ⟨one,two,three,four⟩ := (y.atPoint i j).late (by
      exact_mod_cast (Nat.div_lt_iff_lt_mul r.pos).mp cut)
    refine ⟨one,two,three,?_⟩
    intro far
    apply four
    have le : i*n/x<j-1 := by unfold mid at far;omega
    have fact := (Nat.div_lt_iff_lt_mul r.pos).mp le
    rw [show (j:ℤ)-1=((j-1:ℕ):ℤ) by omega]
    exact_mod_cast fact

theorem one (r : Request a b h d x t K n E) (np : 0<n) (big : n≤E) (J : ℕ) :
    Front ((K*a+t)*b) a b (fun _ => ((J+1)*a+h*x)*b) (E*b) := by
  obtain ⟨_,_,_,_,_,_,p⟩ := inputs r np big
  exact p.build.table.fill r.eqn J

#print axioms inputs
#print axioms one
end PalletLoading.Staggered.Stacks.Meet
