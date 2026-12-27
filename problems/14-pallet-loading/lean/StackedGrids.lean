import GridBatches
import FoldedGrids

/-! Reserve one vertical position at each layer. Every count in the
construction is obtained by a floor and a bound on the terminal count. -/
namespace PalletLoading.Staggered.Stacks
open Finset

variable {a b i j y z t s n I P x N : ℕ} {A Y : ℕ → ℕ}

def stage (a b i y : ℕ) := y*b/a-i

theorem stage_bounds (ap : 0<a) (ab : a≤b) (hi : i≤y) :
    (stage a b i y+i)*a ≤ y*b ∧ y*b < (stage a b i y+i+1)*a := by
  have pos : i≤y*b/a := (Nat.le_div_iff_mul_le ap).2 (Nat.mul_le_mul hi ab)
  rw [stage,Nat.sub_add_cancel pos]
  exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul ap).1 (Nat.lt_succ_self _)⟩

theorem stage_step (ap : 0<a) (ab : a≤b) (hi : i≤y) (step : y<z) :
    stage a b i y ≤ stage a b (i+1) z ∧
    stage a b (i+1) z*a ≤ stage a b i y*a + (z-y)*b := by
  have upper := (stage_bounds ap ab hi).2
  have lower := (stage_bounds ap ab (show i+1≤z by omega)).1
  constructor
  · have st : y*b/a+1≤z*b/a := by
      apply (Nat.le_div_iff_mul_le ap).2
      have go := Nat.mul_le_mul_right b (show y+1≤z from step)
      rw [Nat.succ_mul] at go ⊢
      have := Nat.div_mul_le_self (y*b) a
      omega
    unfold stage
    omega
  simp only [Nat.add_mul,one_mul] at upper lower
  rw [Nat.sub_mul]
  omega

theorem stage_fits (ap : 0<a) (supply : i*a ≤ b) (extra : z*a+1≤y) :
    z*b ≤ stage a b i y := by
  have e : z*b+i≤y*b/a := by
    apply (Nat.le_div_iff_mul_le ap).2
    have lo := Nat.mul_le_mul_right b extra
    rw [Nat.succ_mul,show z*a*b=z*b*a by ring] at lo
    rw [Nat.add_mul]
    omega
  unfold stage
  omega

theorem strict_delta {u v w r : ℕ} (hp : 0<s) (l : u≤v) (m : w≤r)
    (d : v-u+2*s≤r-w) : v/s-u/s < r/s-w/s := by
  have low := (delta_bounds hp l).1
  have high := (delta_bounds hp m).2
  by_contra! bad
  have := Nat.mul_le_mul_right s bad
  omega

structure Wide (s t n : ℕ) (A : ℕ → ℕ) : Prop extends Segment s t n A where
  twice : ∀ j, j<n → 2*s≤A j

theorem Wide.up (p : Wide s t n A) (hj : j<n) (i : ℕ) :
    run s A i j < run s A (i+1) j := by
  have u : rise s A i j < rise s A i (j+1) := by
    unfold rise field
    apply strict_delta p.pos (Nat.mul_le_mul_right _ (Nat.le_succ i))
      (Nat.mul_le_mul_right _ (Nat.le_succ i))
    simp only [total_step A j,Nat.succ_mul,Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
    have := p.twice _ hj
    omega
  have := balance s A i j
  omega

theorem Wide.diagonal (p : Wide s t n A) (hj : j+1<n) (i : ℕ) :
    run s A i (j+1) < run s A (i+1) j := by
  have mono (u k : ℕ) : u*total k A ≤ u*total (k+1) A := by
    rw [total_step]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  unfold run field
  apply strict_delta p.pos (mono _ _) (mono _ _)
  have prev := Nat.mul_le_mul_left i (p.down j hj)
  have := p.twice j (by omega)
  rw [total_step A (j+1),total_step A j]
  rw [Nat.mul_add i _ (A (j+1)),Nat.mul_add (i+1) _ (A j),Nat.succ_mul i (A j)]
  omega

theorem Wide.lower (p : Wide s t n A) (hj : j<n) (i : ℕ) : i ≤ run s A i j := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (p.up hj _))

structure Pass (a b s t n N x I P z : ℕ) (A Y : ℕ → ℕ) : Prop where
  wide : Wide s t n A
  pos : 0<a
  ab : a≤b
  init : I≤P
  base : stage a b I P=x+z
  room : ∀ j, j<n → x≤Y j ∧ Y j≤N
  order : ∀ j, j+1<n → Y (j+1)≤Y j
  enough : ∀ j, j<n → Y j+z≤stage a b (I+s) (P+A j)

def value (a b s I P : ℕ) (A : ℕ → ℕ) (i j : ℕ) :=
  stage a b (I+i) (P+run s A i j)

def level (a b s I P z : ℕ) (A Y : ℕ → ℕ) (i j : ℕ) :=
  min (value a b s I P A i j-z) (Y j)

variable (p : Pass a b s t n N x I P z A Y)
include p

theorem Pass.first (hj : j<n) :
    level a b s I P z A Y 0 j = x := by
  have lo := (p.room _ hj).1
  simp [level,value,run,field,p.base,min_eq_left lo]

theorem Pass.last (hj : j<n) :
    level a b s I P z A Y s j = Y j := by
  rw [level,value,p.wide.toSegment.full]
  have := p.enough _ hj
  omega

theorem Pass.step (hj : j<n) (i : ℕ) :
    value a b s I P A i j ≤ value a b s I P A (i+1) j ∧
    value a b s I P A (i+1) j*a ≤ value a b s I P A i j*a +
      (rise s A i (j+1)-rise s A i j)*b := by
  have q := p.wide.up hj i
  have line := balance s A i j
  have st := stage_step p.pos p.ab (Nat.add_le_add p.init (p.wide.lower hj i))
    (Nat.add_lt_add_left q P)
  have eq : P+run s A (i+1) j-(P+run s A i j) =
      rise s A i (j+1)-rise s A i j := by omega
  rw [eq,Nat.add_assoc I i 1] at st
  exact st

theorem Pass.low (hj : j<n) (i : ℕ) : z≤value a b s I P A i j := by
  induction i with
  | zero => simp [value,run,field,p.base]
  | succ i ih => exact ih.trans (p.step hj i).1

theorem Pass.edge (hj : j<n) (i : ℕ) :
    left a b t (rise s A i) (level a b s I P z A Y (i+1)) j ≤
    right a b t (rise s A i) (level a b s I P z A Y i) j := by
  have top := (p.step hj i).2
  have high := p.wide.toSegment.right_bound (show j+1≤n by omega) i
  have ord := p.wide.toSegment.steps hj i i
  have eq : (t-rise s A i j)*b = (t-rise s A i (j+1))*b +
      (rise s A i (j+1)-rise s A i j)*b := by
    rw [←Nat.add_mul,show t-rise s A i (j+1)+(rise s A i (j+1)-rise s A i j)
      = t-rise s A i j by omega]
  have lower := Nat.mul_le_mul_right a (p.low hj i)
  have bound : level a b s I P z A Y (i+1) j*a ≤ level a b s I P z A Y i j*a +
      (rise s A i (j+1)-rise s A i j)*b := by
    by_cases capped : Y j ≤ value a b s I P A i j-z
    · have q : level a b s I P z A Y (i+1) j ≤ level a b s I P z A Y i j := by
        unfold level
        omega
      exact (Nat.mul_le_mul_right _ q).trans (Nat.le_add_right _ _)
    have q := Nat.mul_le_mul_right a (min_le_left (value a b s I P A (i+1) j-z) (Y j))
    have low : value a b s I P A i j-z ≤ Y j := by omega
    unfold level
    rw [min_eq_left low]
    rw [Nat.sub_mul] at q ⊢
    omega
  unfold left right
  omega

theorem Pass.row (i : ℕ) : SpanRow a b t n N (rise s A i)
    (level a b s I P z A Y i) (level a b s I P z A Y (i+1)) := by
  have r := p.wide.toSegment
  refine ⟨rise_zero _ _ _,r.last _,?_,?_,fun _ hj => p.edge hj _,?_⟩
  · intro j hj
    exact ⟨r.steps hj _ _,r.right_bound hj _⟩
  · intro j hj
    have hi := (p.room _ hj).2
    unfold level
    omega
  · intro j hj
    have d := p.wide.diagonal hj i
    have st := (stage_step p.pos p.ab
      (Nat.add_le_add p.init (p.wide.lower hj i)) (Nat.add_lt_add_left d P)).1
    have o := p.order j hj
    rw [Nat.add_assoc I i 1] at st
    unfold level value
    omega

#print axioms stage_step
#print axioms Pass.row
end PalletLoading.Staggered.Stacks

/-! A run of layers starting from a common position. Return strips
have height ab even if an ordinary layer uses more than one row. -/
namespace PalletLoading.Staggered.Stacks
open Finset

variable {a b d i j u t n N s I P x y z v c K l w : ℕ} {A Y : ℕ → ℕ}

theorem Pass.fill (p : Pass a b s t n N x I P z A Y)
    (np : 0<n) (side : u*b=d*a+1) (start : Ready a b d t n N x v c) :
    ∃ e L, Front (t*b+N*a) a b (sky n (v+s*(u*b)) (d*a) L) e ∧
      Ordered n (t*b+N*a) L ∧ (∀ j, j<n → ∃ r≤t, L j=r*b+Y j*a) ∧
      e+total n Y*a=c+s*(t*b)+n*x*a := by
  obtain ⟨e,L,h,o,f,m⟩ := fill_span side (dvd_mul_left b u) np p.wide.toSegment
    (level a b s I P z A Y) (fun i _ => p.row i) (fun _ hj => p.first hj) rfl start
  refine ⟨e,L,h,o,?_,?_⟩
  · intro j hj
    simpa only [p.last hj] using f j hj
  · have eq : total n (level a b s I P z A Y s)=total n Y :=
      sum_congr rfl (fun j hj => p.last (mem_range.mp hj))
    rw [eq] at m
    exact m

def common (a b n t i : ℕ) := stage a b (n*i) (i*t)

theorem fresh_pos (ap : 0<a) (ab : a≤b) (ta : t<a) (tp : 0<t)
    (supply : n*turn a t z*a ≤ b) :
    ∃ y<b, common a b n t (turn a t z)=y+z*b := by
  by_cases e : z=0
  · exact ⟨0,by omega,by simp [common,stage,turn,e]⟩
  obtain ⟨lo,hi⟩ := turn_bounds (a:=a) tp (show 0<z by omega)
  have lb := stage_fits ap supply (z:=z) lo
  have ub : turn a t z*t*b/a < (z+1)*b := by
    apply (Nat.div_lt_iff_lt_mul ap).2
    have aux := Nat.mul_lt_mul_of_pos_right
      (show turn a t z*t < (z+1)*a by rw [Nat.succ_mul];omega) (show 0<b by omega)
    rw [show (z+1)*b*a=(z+1)*a*b by ring]
    exact aux
  unfold common
  refine ⟨stage a b (n*turn a t z) (turn a t z*t)-z*b,?_,by omega⟩
  rw [Nat.succ_mul] at ub
  unfold stage
  omega

theorem band (np : 0<n) (wt : 2*n≤t) (ap : 0<a) (ab : a≤b)
    (side : u*b=d*a+1) (hp : 0<w)
    (base : common a b n t i=x+z)
    (top : common a b n t (i+w)=y+z)
    (small : x≤y) (high : y≤N)
    (start : Ready a b d t n N x v c) :
    ∃ e L, Front (t*b+N*a) a b (sky n (v+n*w*(u*b)) (d*a) L) e ∧
      Ordered n (t*b+N*a) L ∧ (∀ j, j<n → ∃ r≤t, L j=r*b+y*a) ∧
      e+n*y*a=c+n*w*(t*b)+n*x*a := by
  have wide : Wide (n*w) t n (fun _ => w*t) := by
    have tw : 2*(n*w) ≤ w*t := by
      rw [← Nat.mul_assoc,Nat.mul_comm w]
      exact Nat.mul_le_mul_right _ wt
    refine ⟨⟨Nat.mul_pos np hp,?_,fun _ _ => by omega,fun _ _ => le_refl _⟩,fun _ _ => tw⟩
    simp only [total,sum_const,card_range,smul_eq_mul,Nat.mul_assoc]
  have ini : n*i≤i*t := by
    rw [Nat.mul_comm i t]
    exact Nat.mul_le_mul_right _ (by omega)
  have step : Pass a b (n*w) t n N x (n*i) (i*t) z
      (fun _ => w*t) (fun _ => y) := by
    refine ⟨wide,ap,ab,ini,base,fun _ _ => ⟨small,high⟩,fun _ _ => le_refl _,?_⟩
    intro j _
    unfold common at top
    rw [Nat.mul_add,Nat.add_mul] at top
    exact top.ge
  have out := step.fill np side start
  simpa only [total,sum_const,card_range,smul_eq_mul] using out

theorem returns (ap : 0<a) (ab : a≤b) (np : 0<n) (wt : 2*n≤t) (ta : t<a)
    (room : n*d≤b) (side : u*b=d*a+1) (wide : 2≤K)
    (supply : n*turn a t z*a≤b) (budget : z≤l*(K-1)) :
    ∃ r≤l, ∃ x<b, ∃ c, common a b n t (turn a t z)=x+z*b ∧
      Ready a b d t n (K*b) x (n*turn a t z*(u*b)+r*(a*b)) c ∧
      c+n*(x+z*b)*a=n*turn a t z*(t*b) := by
  have tp : 0<t := by omega
  have bp : 0<b := by omega
  induction l generalizing z with
  | zero =>
    have eq : z=0 := by simpa using budget
    refine ⟨0,le_refl _,0,bp,0,by simp [common,stage,turn,eq],?_,by simp [turn,eq]⟩
    simpa [turn,eq] using (initial (a:=a) (b:=b) (d:=d) (t:=t) (n:=n) (N:=K*b))
  | succ l ih =>
    by_cases e : z=0
    · refine ⟨0,by omega,0,bp,0,by simp [common,stage,turn,e],?_,by simp [turn,e]⟩
      simpa [turn,e] using (initial (a:=a) (b:=b) (d:=d) (t:=t) (n:=n) (N:=K*b))
    rw [Nat.succ_mul] at budget
    let i := z-(K-1)
    have less : i<z := by unfold i; omega
    have cost : z-i≤K-1 := by unfold i; omega
    have grow := turn_increasing (a:=a) tp ta less
    have si := (Nat.mul_le_mul_right a (Nat.mul_le_mul_left n grow.le)).trans supply
    obtain ⟨r,hr,x,hx,c,ex,ready,prev⟩ := ih si (by unfold i;omega)
    obtain ⟨y,hy,ey⟩ := fresh_pos ap ab ta tp supply
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le grow.le
    let Y := y+(z-i)*b
    have back : Y+i*b = y+z*b := by
      unfold Y
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right b less.le
      omega
    have ok : x ≤ Y := by
      have f := Nat.le_mul_of_pos_left b (show 0<z-i by omega)
      unfold Y
      omega
    have above : Y ≤ K*b := by
      have cap := Nat.mul_le_mul_right b cost
      rw [Nat.sub_mul K,one_mul] at cap
      have := Nat.le_mul_of_pos_left b (show 0<K by omega)
      unfold Y
      omega
    have top : common a b n t (turn a t i+w)=Y+i*b := by rw [←hw,ey,back]
    obtain ⟨f,L,p,_,sh,mass⟩ := band np wt ap ab side
      (show 0<w by omega) ex top ok above ready
    have slide : b ∣ Y-y := by
      unfold Y
      rw [Nat.add_sub_cancel_left]
      exact dvd_mul_left _ _
    have nxt := return_ready room (show y≤Y by unfold Y; omega) above slide p sh
    refine ⟨r+1,by omega,y,hy,f,ey,?_,?_⟩
    · rw [hw,show n*(turn a t i+w)*(u*b)+(r+1)*(a*b)=
          n*turn a t i*(u*b)+r*(a*b)+n*w*(u*b)+a*b by ring]
      exact nxt
    rw [hw,←back]
    ring_nf at mass prev ⊢
    omega

#print axioms band
#print axioms returns
end PalletLoading.Staggered.Stacks

/-! Size of the final portion of a run of vertical stacks. The factor
two in the minimum demand pays for rounding a quotient at both ends. -/
namespace PalletLoading.Staggered.Stacks

variable {a b d q m s t K u z w p : ℕ}

private theorem twice_two (tp : 0<t) (ta : t+2*q<a) (sa : 2*s<a)
    (thin : p<q) (area : s*t=(2*q+p)*a+q) (defw : w=a/t+1) :
    2*s+w*t≤2*a+1+2*q*w := by
  have top : s*t ≤ 3*q*a := by
    have up := Nat.mul_le_mul_right a (show 2*q+p+1≤3*q by omega)
    rw [Nat.succ_mul] at up
    omega
  by_cases big : a<2*t
  · have lt : a/t<2 := (Nat.div_lt_iff_lt_mul tp).2 big
    have lb : 1≤a/t := (Nat.le_div_iff_mul_le tp).2 (by rw [one_mul];omega)
    rw [show w=2 by omega]
    by_cases small : a≤8*q
    · omega
    have ab : a+2*q≥s+t := by
      apply le_of_mul_le_mul_right _ tp
      have r : (0:ℤ) ≤ (2*(t:ℤ)-a)*(a-2*(q:ℤ)-t) :=
        mul_nonneg (by omega) (by omega)
      have e : (0:ℤ) ≤ ((a:ℤ)-8*q)*(a-(t:ℤ)) :=
        mul_nonneg (by omega) (by omega)
      zify at top ⊢
      nlinarith only [top,r,e]
    omega
  have tlo : 2*(2*q+p)<t := by
    by_contra! bad
    have l := Nat.mul_le_mul_right a bad
    have m := Nat.mul_le_mul_right t sa.le
    nlinarith only [area,l,m,thin]
  have up : w*t ≤ a+t := by
    rw [defw,Nat.succ_mul]
    have := Nat.div_mul_le_self a t
    omega
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le (show w*t≤2*a+1 by omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2*q≤t by omega)
  have bound : 2*p*a≤r*A := by
    have low := Nat.mul_le_mul (show 4*p≤r by omega) (show a≤2*A by omega)
    nlinarith only [low]
  apply le_of_mul_le_mul_right _ tp
  have m : s*t=p*a+q*(w*t+A) := by rw [← hA,area];ring
  have mul : (2*q+r)*A=t*A := congrArg (·*A) hr.symm
  nlinarith only [m,hA,bound,mul,congrArg (·*t) hA]

theorem twice_tail (tp : 0<t) (qp : 0<q) (qm : q≤m)
    (ta : t+2*q<a) (sa : 2*s<a) (area : s*t=m*a+q)
    (wide : 2≤K) (budget : z≤(K-1)*(K-1))
    (earlier : z=0 ∨ q*(K-1+z)<m) (hh : w=turn a t z) :
    2*s+w*t≤m/q*a+1+2*q*w := by
  by_cases ze : z=0
  · have m1 : 1≤m/q := (Nat.le_div_iff_mul_le qp).2 (by simpa)
    have lo := Nat.le_mul_of_pos_left a m1
    simp only [hh,turn,if_pos ze,zero_mul,Nat.mul_zero]
    omega
  have base := earlier.resolve_left ze
  have lo : K-1+z≤m/q := (Nat.le_div_iff_mul_le qp).2 (by rw [Nat.mul_comm];exact base.le)
  have ws := (turn_bounds (a:=a) tp (show 0<z by omega)).2
  by_cases v : z+2≤m/q
  · have lt := Nat.mul_le_mul_right a v
    rw [Nat.add_mul] at lt
    rw [hh]
    omega
  have ke : K=2 := by omega
  rw [ke] at budget
  have zo : z=1 := by omega
  have mo : m/q=2 := by omega
  rw [turn,if_neg ze,zo,one_mul] at hh
  have part := Nat.mod_lt m qp
  have eq := Nat.div_add_mod m q
  rw [mo,Nat.mul_comm q 2] at eq
  rw [mo]
  exact twice_two tp ta sa part (by rw [eq,area]) hh

#print axioms twice_tail
end PalletLoading.Staggered.Stacks

/-! The returned stack construction for an arbitrary modular inverse.
The two wall period counts, number of layers, stack height and number
of common returns are all parameters. -/
namespace PalletLoading.Staggered.Stacks

variable {a b d u q m s t K z w S r x c e J : ℕ}

theorem final_pass (ap : 0<a) (ab : a≤b) (qp : 0<q) (qt : q≤t)
    (wx : 2*s+w*t≤m/q*a+1+2*q*w)
    (span : s=q*w+S) (supply : s*a≤b) (low : z<m/q) (high : m≤q*(K+z))
    (small : x<b) (bal : common a b q t w=x+z*b) (seg : Segment S t q (need a m q w t)) :
    Pass a b S t q (K*b) x (q*w) (w*t) (z*b) (need a m q w t) (remaining m q z b) := by
  have ge (j : ℕ) : m/q≤loadAt m q j := by unfold loadAt;omega
  have big (j : ℕ) : 2*S+w*t≤loadAt m q j*a+1 := by
    have l := Nat.mul_le_mul_right a (ge j)
    rw [span, Nat.mul_add 2,←Nat.mul_assoc 2 q w] at wx
    omega
  have tw : Wide S t q (need a m q w t) := by
    refine ⟨seg,?_⟩
    intro j _
    have := big j
    unfold need demands
    omega
  refine ⟨tw,ap,ab,?_,bal,?_,?_,?_⟩
  · rw [Nat.mul_comm w t]
    exact Nat.mul_le_mul_right _ qt
  · intro j _
    have lo := ge j
    have hi := load_le high qp j
    unfold remaining
    exact ⟨small.le.trans (Nat.le_mul_of_pos_left _ (by omega)),
           Nat.mul_le_mul_right _ (by omega)⟩
  · intro j _
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (load_dec m q j) _)
  · intro j _
    have l := ge j
    have enough : (loadAt m q j-z)*b+z*b=loadAt m q j*b := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    unfold remaining
    rw [enough,←span]
    apply stage_fits ap supply
    have := big j
    unfold need demands
    omega

private theorem total_loss (qp : 0<q) (low : z<m/q)
    (ar : s*t=m*a+q) (span : s=q*w+S)
    (base : c+q*(x+z*b)*a=q*w*(t*b))
    (endpt : e+total q (remaining m q z b)*a=c+S*(t*b)+q*x*a) :
    e=q*b := by
  have count := congrArg (·*a) (final_sum qp low.le b)
  have loss := congrArg (·*b) ar
  rw [span] at loss
  dsimp only at count loss
  ring_nf at count loss base endpt
  omega

theorem folded (side : u*b=d*a+1) (ab : a≤b) (up : 2≤u)
    (qp : 0<q) (qm : q≤m) (ta : t+u*q<a) (sa : u*(s+q)<a)
    (ar : s*t=m*a+q) (supply : s*a≤b)
    (wide : 2≤K) (order : J+1≤K)
    (budget : m≤q*((K-1)*(J+1)+1)) (n : ℕ) :
    RealPacks ((K*a+t)*b) (((J+1)*a+u*s)*b) a b n ↔
      n≤((K*a+t)*b)*(((J+1)*a+u*s)*b)/(a*b) := by
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have st : 2*s+2*q<a := by
    have le := Nat.mul_le_mul_right (s+q) up
    rw [Nat.mul_add] at le
    omega
  have qt : t+2*q<a := by
    have le := Nat.mul_le_mul_right q up
    omega
  have mt : 2*m<t := by
    by_contra! bad
    have f := Nat.mul_le_mul_right a bad
    have g := Nat.mul_le_mul_right t (show 2*s≤a by omega)
    nlinarith only [f,g,ar,qp]
  have room : q*d≤b := by
    apply le_of_mul_le_mul_right _ ap
    have low := Nat.mul_le_mul_right b (show u*q≤a by omega)
    calc
      q*d*a ≤ q*(d*a+1) := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (by omega)
      _ = u*q*b := by rw [←side];ring
      _ ≤ b*a := by rwa [Nat.mul_comm b a]
  have cap : m≤q*m := Nat.le_mul_of_pos_left m qp
  obtain ⟨z,zr,_,high,earlier⟩ := period_choice qp cap wide budget
  let w := turn a t z
  have top : z≤(K-1)*(K-1) := zr.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨S,span,seg,low⟩ := finish_bounds (h:=w) (t:=t) (a:=a) (s:=s) (by omega) qp (by omega) (by omega)
    ar wide qm top earlier rfl
  have twice := twice_tail (t:=t) (s:=s) (by omega) qp qm qt (by omega) ar wide top earlier (rfl : w=turn a t z)
  have pr : q*turn a t z*a≤b := (Nat.mul_le_mul_right a (show q*w≤s by omega)).trans supply
  obtain ⟨r,hr,x,hx,c,bal,start,pre⟩ :=
    returns ap ab qp (by omega : 2*q≤t) (by omega) room side wide pr zr
  have part := final_pass (t:=t) ap ab qp (by omega) twice span supply low high hx bal seg
  obtain ⟨e,L,p,ord,shape,hcnt⟩ := part.fill qp side start
  have exactE := total_loss qp low ar span pre hcnt
  have wd : b ∣ t*b+K*b*a := dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have edge (j : ℕ) (hj : j<q) : b ∣ L j := by
    obtain ⟨k,_,eq⟩ := shape j hj
    rw [eq,remaining]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have rem : r*b+q*d≤(J+1)*b := by
    have le := Nat.mul_le_mul_right b hr
    rw [Nat.succ_mul]
    omega
  obtain ⟨v,fill⟩ := Nat.exists_eq_add_of_le rem
  have ready := p.top ord (dvd_mul_left _ _) wd edge (dvd_mul_left a v)
  have height : q*turn a t z*(u*b)+r*(a*b)+S*(u*b)+q*(d*a)+v*a = ((J+1)*a+u*s)*b := by
    calc
      _ = (r*b+q*d+v)*a+(q*w+S)*(u*b) := by dsimp [w];ring
      _ = _ := by rw [←fill,←span];ring
  rw [height,exactE,show t*b+K*b*a=(K*a+t)*b by ring] at ready
  exact ready.tight ap bp (Nat.mul_lt_mul_of_pos_right (by omega) bp)

theorem original {A B U V g : ℕ} (gp : 0<g) (gu : g ∣ U) (gv : g ∣ V)
    (width : A/g=(K*a+t)*b) (height : B/g=((J+1)*a+u*s)*b)
    (short : U/g=a) (long : V/g=b) (side : u*b=d*a+1) (ab : a≤b) (up : 2≤u)
    (qp : 0<q) (qm : q≤m) (ta : t+u*q<a) (sa : u*(s+q)<a)
    (ar : s*t=m*a+q) (supply : s*a≤b) (wide : 2≤K) (order : J+1≤K)
    (budget : m≤q*((K-1)*(J+1)+1)) (n : ℕ) :
    RealPacks A B U V n ↔ n≤((K*a+t)*b)*(((J+1)*a+u*s)*b)/(a*b) := by
  rw [normalize_factor gp gu gv,width,height,short,long]
  exact folded side ab up qp qm ta sa ar supply wide order budget n

#print axioms final_pass
#print axioms folded
#print axioms original
end PalletLoading.Staggered.Stacks
