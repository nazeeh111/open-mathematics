import JointProfiles
import BuildArray
import Normalize

/-! A column of gaps prescribes a sequence of elementary actions for
either tile orientation. An arbitrary subdivision is allowed. -/
namespace PalletLoading.Fronts

variable {m w a b H c d x y z F : ℕ} {u v r : Front} {ds es : List ℕ}

structure Axis (m w : ℕ) : Prop where
  hm : 0<m
  hw : 0<w
  cop : m.Coprime w

namespace Axis
variable (A : Axis m w)

def level (n : ℕ) := (Nat.chineseRemainder A.cop n 0).val

theorem lt (n : ℕ) : A.level n<m*w :=
  Nat.chineseRemainder_lt_mul A.cop n 0 A.hm.ne' A.hw.ne'

theorem mv (n : ℕ) : A.level n ≡ n [MOD m] :=
  (Nat.chineseRemainder A.cop n 0).property.1

theorem ov (n : ℕ) : A.level n ≡ 0 [MOD w] := (Nat.chineseRemainder A.cop n 0).property.2

theorem dv (n : ℕ) : w ∣ A.level n := by
  have h : A.level n ≡ 0 [MOD w] := (Nat.chineseRemainder A.cop n 0).property.2
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h)

theorem same {i j : ℕ} (e : i ≡ j [MOD m]) : A.level i = A.level j := by
  have u : A.level i ≡ A.level j [MOD w] :=
    (A.ov i).trans (A.ov j).symm
  exact (congruent_product A.cop (((A.mv _).trans e).trans (A.mv _).symm) u).eq_of_lt_of_lt
    (A.lt _) (A.lt _)

theorem zero : A.level 0=0 := by
  have b : A.level 0 ≡ 0 [MOD w] := A.ov 0
  exact (congruent_product A.cop (A.mv 0) b).eq_of_lt_of_lt (A.lt 0)
    (Nat.mul_pos A.hm A.hw)

def pair (i j : ℕ) : PairOfHeights m w :=
  ⟨A.level i,A.level j,A.lt i,A.lt j,A.dv i,A.dv j⟩

def band (H z : ℕ) : Front := col (z%m) (A.level H)
def edge (c g i j : ℕ) := word m w c g (A.pair i j)

theorem band_eq {i j : ℕ} (k : ℕ) (h : i ≡ j [MOD m]) :
    A.band k i=A.band k j := by
  unfold band
  rw [show i%m=j%m from h]

theorem edge_start {i j : ℕ} (c g : ℕ)
    (y : i ≡ H [MOD m]) (u : j ≡ 0 [MOD m]) :
    A.edge c g i j=A.band H g := by
  simp [edge,band,word,pair,A.same y,A.same u,A.zero,col]

theorem edge_end {i j : ℕ} (c g : ℕ)
    (u : i ≡ 0 [MOD m]) (y : j ≡ H [MOD m]) :
    A.edge c g i j=A.band H (g+c) := by
  simp [edge,band,word,pair,A.same u,A.same y,A.zero,col]

theorem piece {i j : ℕ} (c g : ℕ) (d : ℕ) (h : i+d+j ≡ H [MOD m]) :
    Action m w H c d (A.edge c g (i+d) j) (A.edge c g i (j+d)) := by
  refine ⟨g,A.pair (i+d) j,A.pair i (j+d),rfl,rfl,?_,?_,?_⟩
  · exact ((A.mv (i+d)).add (A.mv j)).trans h
  · rw [show i+d+j=i+(j+d) by omega] at h
    exact ((A.mv i).add (A.mv (j+d))).trans h
  · exact (A.mv (i+d)).trans ((A.mv i).add_right d).symm

end Axis

inductive Trail (m w H c : ℕ) : List ℕ → Front → Front → Prop
  | nil (u : Front) : Trail m w H c [] u u
  | step {d ds u v r} (one : Action m w H c d u v)
      (rest : Trail m w H c ds v r) : Trail m w H c (d::ds) u r

theorem Trail.append (l : Trail m w H c ds u v) (k : Trail m w H c es v r) :
    Trail m w H c (ds++es) u r := by
  induction l with
  | nil => exact k
  | step one _ ih => exact .step one (ih k)

namespace Axis
variable (A : Axis m w)

theorem split (c g i j : ℕ) (l : List ℕ) (h : i+l.sum+j ≡ H [MOD m]) :
    Trail m w H c l (A.edge c g (i+l.sum) j) (A.edge c g i (j+l.sum)) := by
  induction l generalizing j with
  | nil => simp only [List.sum_nil,add_zero]; exact .nil _
  | cons d l ih =>
    rw [List.sum_cons] at h ⊢
    have start : i+(d+l.sum)=i+l.sum+d := by omega
    rw [start] at h ⊢
    have after : i+l.sum+(j+d) ≡ H [MOD m] := by
      rw [show i+l.sum+(j+d)=i+l.sum+d+j by omega]
      exact h
    rw [← add_assoc j d l.sum]
    exact .step (A.piece c g d h) (ih (j+d) after)

theorem forward (c g : ℕ) (e : ds.sum ≡ H [MOD m]) :
    Trail m w H c ds (A.band H g) (A.band H (g+c)) := by
  have move := A.split c g 0 0 ds (H:=H) (by simp only [zero_add,add_zero]; exact e)
  simp only [zero_add] at move
  rwa [A.edge_start c g e (Nat.ModEq.refl 0),A.edge_end c g (Nat.ModEq.refl 0) e] at move

theorem reverse (c g : ℕ) (e : H+ds.sum ≡ 0 [MOD m]) :
    Trail m w H c ds (A.band H (g+c)) (A.band H g) := by
  have st : H+ds.sum+H ≡ H [MOD m] := by
    simpa only [zero_add] using e.add_right H
  have move := A.split c g H H ds st
  rwa [A.edge_end c g e (Nat.ModEq.refl H),A.edge_start c g (Nat.ModEq.refl H) e] at move

theorem loop (c g : ℕ) (e : ds.sum ≡ 0 [MOD m]) :
    Trail m w H c ds (A.band H g) (A.band H g) := by
  have st : H+ds.sum ≡ H [MOD m] := by simpa only [add_zero] using e.add_left H
  have move := A.split c g H 0 ds (H:=H) (by simpa only [add_zero] using st)
  rw [zero_add] at move
  rwa [A.edge_start c g st (Nat.ModEq.refl 0),A.edge_start c g (Nat.ModEq.refl H) e] at move

end Axis
#print axioms Axis.forward
#print axioms Axis.reverse
#print axioms Axis.loop



inductive Cuts : List ℕ → List ℕ → Prop
  | empty : Cuts [] []
  | piece {x : ℕ} {xs u v : List ℕ} (amount : u.sum=x) (tail : Cuts xs v) :
      Cuts (x::xs) (u++v)

namespace Cuts

variable {X Y Z R : List ℕ} {b x y : ℕ}

theorem total (p : Cuts X Z) : Z.sum=X.sum := by
  induction p with
  | empty => rfl
  | piece amount _ ih => rw [List.sum_append,List.sum_cons,amount,ih]

theorem extend (p : Cuts (y::X) Z) (r : x+y=b) : Cuts (b::X) (x::Z) := by
  cases p with
  | @piece _ _ u v amt tail =>
    exact .piece (u:=x::u) (by rw [List.sum_cons,amt,r]) tail

theorem prependOne (p : Cuts X Z) (x : ℕ) : Cuts (x::X) (x::Z) :=
  .piece (u:=[x]) (by simp) p

theorem split (p : Cuts (X++Y) Z) :
    ∃ A B, Z=A++B ∧ Cuts X A ∧ Cuts Y B := by
  induction X generalizing Z with
  | nil => exact ⟨[],Z,rfl,.empty,p⟩
  | cons x xs ih =>
    rw [List.cons_append] at p
    cases p with
    | @piece _ _ u v amt tail =>
      obtain ⟨g,h,rfl,p1,p2⟩ := ih tail
      exact ⟨u++g,h,(List.append_assoc ..).symm,.piece amt p1,p2⟩

theorem zero (h : X.sum=0) : Cuts X [] := by
  induction X with
  | nil => exact .empty
  | cons x xs ih =>
    rw [List.sum_cons] at h
    exact .piece (u:=[]) (v:=[]) (by simp; omega) (ih (by omega))

private theorem joint (n : ℕ) (X Y : List ℕ)
    (enough : X.length+Y.length≤n+1)
    (e : X.sum=Y.sum) (lim : ∀ z∈X, z≤b) :
    ∃ Z, Cuts X Z ∧ Cuts Y Z ∧ (∀ z∈Z, z≤b) ∧ Z.length≤n := by
  induction n generalizing X Y with
  | zero =>
    rcases (by omega : X.length=0 ∨ Y.length=0) with hx | hy
    · have nx : X=[] := List.length_eq_zero_iff.mp hx
      subst X
      exact ⟨[],.empty,zero e.symm,by simp,le_rfl⟩
    · have ny : Y=[] := List.length_eq_zero_iff.mp hy
      subst Y
      exact ⟨[],zero e,.empty,by simp,le_rfl⟩
  | succ n ih =>
    cases X with
    | nil => exact ⟨[],.empty,zero e.symm,by simp,Nat.zero_le _⟩
    | cons x xs =>
      cases Y with
      | nil => exact ⟨[],zero e,.empty,by simp,Nat.zero_le _⟩
      | cons y ys =>
        rw [List.length_cons,List.length_cons] at enough
        rw [List.sum_cons,List.sum_cons] at e
        simp only [List.forall_mem_cons] at lim
        by_cases h : x≤y
        · obtain ⟨z,r,s,bd,nz⟩ := ih xs ((y-x)::ys)
            (by rw [List.length_cons]; omega)
            (by rw [List.sum_cons]; omega) lim.2
          exact ⟨x::z,r.prependOne x,s.extend (by omega),
            by simpa only [List.forall_mem_cons] using And.intro lim.1 bd,
            by rw [List.length_cons]; omega⟩
        · have l : ∀ z∈(x-y)::xs, z≤b := by
            rw [List.forall_mem_cons]
            exact ⟨by omega,lim.2⟩
          obtain ⟨z,r,s,bd,nz⟩ := ih ((x-y)::xs) ys
            (by rw [List.length_cons]; omega) (by rw [List.sum_cons]; omega) l
          exact ⟨y::z,r.extend (by omega),s.prependOne y,
            by rw [List.forall_mem_cons]; exact ⟨by omega,bd⟩,
            by rw [List.length_cons]; omega⟩

theorem common {b : ℕ} (X Y : List ℕ) (e : X.sum=Y.sum) (lim : ∀ z∈X, z≤b) :
    ∃ Z, Cuts X Z ∧ Cuts Y Z ∧ (∀ z∈Z, z≤b) ∧ Z.length≤X.length+Y.length-1 :=
  joint _ X Y (by omega) e lim

end Cuts

#print axioms Cuts.common
end PalletLoading.Fronts


/-! Repeated primary and return columns. The proof is uniform in any
common subdivision, including empty or zero-height pieces. -/
namespace PalletLoading.Fronts
namespace Axis

variable {m w H c i j k x y f : ℕ} {X Y : List ℕ} (A : Axis m w)

def Course (H c : ℕ) (L : List ℕ) (x y : ℕ) : Prop :=
  ∀ ⦃ds⦄, Cuts L ds → Trail m w H c ds (A.band H x) (A.band H y)

theorem Course.concat {A : Axis m w} (p : A.Course H c X i j)
    (q : A.Course H c Y j k) : A.Course H c (X++Y) i k := by
  intro ds cut
  obtain ⟨g,h,rfl,x,y⟩ := cut.split
  exact (p x).append (q y)

theorem Course.change {A : Axis m w} (p : A.Course H c X i j)
    (l : x ≡ i [MOD m]) (r : y ≡ j [MOD m]) : A.Course H c X x y := by
  intro ds cut
  rw [A.band_eq H l,A.band_eq H r]
  exact p cut

theorem point (H c i : ℕ) : A.Course H c [] i i := by
  intro ds cut
  cases cut
  exact .nil _

theorem units (c x : ℕ) (f0 : f ≡ H [MOD m]) (n : ℕ) :
    A.Course H c (List.replicate n f) x (x+n*c) := by
  induction n with
  | zero => simpa using A.point H c x
  | succ n ih =>
    have move : A.Course H c [f] (x+n*c) (x+n*c+c) := by
      intro ds cut
      apply A.forward
      rw [cut.total, List.sum_singleton]
      exact f0
    rw [Nat.succ_mul, ← add_assoc]
    have z := ih.concat move
    rw [show [f]=List.replicate 1 f by rfl,← List.replicate_add] at z
    exact z

theorem unitsBack (c y : ℕ) (f0 : H+f ≡ 0 [MOD m]) (n : ℕ) :
    A.Course H c (List.replicate n f) (y+n*c) y := by
  induction n with
  | zero => simpa using A.point H c y
  | succ n ih =>
    have move : A.Course H c [f] (y+n*c+c) (y+n*c) := by
      intro ds cut
      apply A.reverse
      rw [cut.total, List.sum_singleton]
      exact f0
    rw [Nat.succ_mul,← add_assoc,List.replicate_succ]
    exact move.concat ih

theorem returns (H c x : ℕ) (f0 : f ≡ 0 [MOD m]) (n : ℕ) :
    A.Course H c (List.replicate n f) x x := by
  induction n with
  | zero => exact A.point H c x
  | succ n ih =>
    have move : A.Course H c [f] x x := by
      intro ds cut
      apply A.loop
      rw [cut.total,List.sum_singleton]
      exact f0
    rw [List.replicate_succ]
    exact move.concat ih

end Axis

def target (m : ℕ) (neg : Bool) (delta : ℕ) := if neg then m-delta else delta
def mainHeight (m H f : ℕ) (neg : Bool) : Prop :=
  if neg then H+f ≡ 0 [MOD m] else f ≡ H [MOD m]

theorem target_zero (m : ℕ) (t : Bool) : target m t 0 ≡ 0 [MOD m] := by
  cases t <;> simp [target,Nat.ModEq]

theorem primary {m w H f : ℕ} {neg : Bool}
    (A : Axis m w) (valid : mainHeight m H f neg)
    (x n c : ℕ) (h : x+n*c≤m) :
    A.Course H c (List.replicate n f) (target m neg x) (target m neg (x+n*c)) := by
  cases neg
  · exact A.units c x valid n
  · have rule := A.unitsBack c (m-(x+n*c)) valid n
    rw [show m-(x+n*c)+n*c=m-x by omega] at rule
    exact rule

end PalletLoading.Fronts


/-! From matching columns to real placement by a single sequence of fronts. -/
namespace PalletLoading.Fronts
open Regions

variable {a b H B c d W i j x y : ℕ} {m w : ℕ}
  {X Y ds : List ℕ} {u v s t : Front} {neg : Bool}

theorem mergeTrail (a0 : 0<a) (ab : a<b) (cop : a.Coprime b)
    (h : a*b+2*conductor a b≤H) (bb : a*b ∣ B) (cc : c≤b) (bounded : ∀ z∈ds,z≤b)
    (p : Trail b a H c ds u v) (q : Trail a b H c ds s t) :
    Span a b (offset B (profile H u s))
      (offset (B+ds.length*(7*(a*b))) (profile H v t)) (c*ds.sum) := by
  induction ds generalizing B u s with
  | nil =>
    cases p
    cases q
    simpa using Span.same (a:=a) (b:=b) (offset B (profile H v t))
  | cons d ds ih =>
    cases p with
    | step p0 p1 =>
      cases q with
      | step q0 q1 =>
        rw [List.forall_mem_cons] at bounded
        have first := combine a0 ab cop bb cc bounded.1 h p0 q0
        have second := ih (dvd_add bb (dvd_mul_left (a*b) 7)) bounded.2 p1 q1
        rw [List.sum_cons,List.length_cons,Nat.succ_mul,mul_add c,add_comm (ds.length*_),
            ← add_assoc B]
        exact first.next second

theorem stage (a0 : 0<a) (ab : a<b)
    (h : a*b+2*conductor a b≤H) (bb : a*b ∣ B) (cc : c≤b)
    (eq : X.sum=Y.sum) (bd : ∀ z∈X,z≤b)
    {hor : Axis b a} {ver : Axis a b}
    (p : hor.Course H c X i j) (q : ver.Course H c Y x y) :
    ∃ k, k≤X.length+Y.length-1 ∧
    Span a b (offset B (profile H (hor.band H i) (ver.band H x)))
      (offset (B+k*(7*(a*b))) (profile H (hor.band H j) (ver.band H y))) (c*X.sum) := by
  obtain ⟨z,m,n,hz,lim⟩ := Cuts.common X Y eq bd
  refine ⟨z.length,lim,?_⟩
  have full := mergeTrail a0 ab ver.cop h bb cc hz (p m) (q n)
  rw [m.total] at full
  exact full

private theorem null_initial (k l H : ℕ) (h : k+l ≤ H) :
    offset 0 (profile H (col 0 k) (col 0 l)) = col 0 H := by
  unfold profile
  rw [show (col 0 k).length=k by simp [col],show (col 0 l).length=l by simp [col],
      join_col,join_col,offset_col]
  rw [show k+l+(H-k-l)=H by omega,zero_add]

private theorem first_action {P : Axis m w} (C : P.Course H c [d] i j) :
    Action m w H c d (P.band H i) (P.band H j) := by
  have cut := (Cuts.empty).prependOne d
  have u := C cut
  cases u with
  | step act rest =>
    cases rest
    exact act

theorem start_stage (a0 : 0<a) (ab : a<b) (h : a*b+2*conductor a b≤H)
    (hor : Axis b a) (ver : Axis a b)
    (cc : c≤b) (dd : d≤b) (free : a ∣ c) (valid : mainHeight b H d neg) :
    Span a b (col 0 H)
      (offset (7*(a*b)) (profile H (hor.band H (target b neg c)) (ver.band H 0)))
      (c*d) := by
  have st := primary hor valid 0 1 c (by simpa using cc)
  rw [one_mul,zero_add] at st
  have m : hor.Course H c [d] 0 (target b neg c) :=
    st.change (target_zero b neg).symm (Nat.ModEq.refl _)
  let j := H+d*a-d
  have ha' : d≤d*a := by simpa only [mul_one] using Nat.mul_le_mul_left d (show 1≤a from a0)
  have v : j+d ≡ H [MOD a] := by
    rw [show j+d=H+d*a by dsimp [j];omega]
    exact add_neutral (dvd_mul_left _ _) _
  have v2 : 0+d+j ≡ H [MOD a] := by rw [zero_add,add_comm d j];exact v
  have mv := ver.piece c 0 d v2
  rw [ver.edge_end c 0 (Nat.ModEq.refl 0) v,zero_add,zero_add,
      ver.band_eq H (show c ≡ 0 [MOD a] from by simpa [Nat.ModEq] using Nat.mod_eq_zero_of_dvd free)] at mv
  have step := combine a0 ab ver.cop (dvd_zero _) cc dd h (first_action m) mv
  have before : ver.edge c 0 d j = col 0 (ver.level d+ver.level j) := by
    simp only [Axis.edge,Axis.pair,word,zero_add,Nat.zero_mod,Nat.mod_eq_zero_of_dvd free,
      join_col]
  rw [before,zero_add] at step
  have band : hor.band H 0 = col 0 (hor.level H) := by simp [Axis.band]
  rw [band,null_initial] at step
  · exact step
  · have v3 : d+j ≡ H [MOD a] := by rw [add_comm];exact v
    have z1 := (ver.mv d).add (ver.mv j)
    have z2 := extra_mod (hor.dv H) (ver.level d+ver.level j)
    have z3 := add_neutral (dvd_add (ver.dv d) (ver.dv j)) (hor.level H)
    apply cap _ (congruent_product ver.cop (z2.trans (z1.trans v3)) (z3.trans (hor.mv H)))
    have z4 := margin (hor.lt H) (hor.dv H)
    rw [mul_comm b a] at z4
    have z5 := margin (ver.lt d) (ver.dv d)
    have z6 := margin (ver.lt j) (ver.dv j)
    have z7 := small_sum a0 (show 0<b by omega)
    have z8 : a ≤ a*b := by simpa only [mul_one] using Nat.mul_le_mul_left a (show 1≤b by omega)
    omega

theorem finish_stage (a0 : 0<a) (ab : a<b) (h : a*b+2*conductor a b≤H)
    (hor : Axis b a) (ver : Axis a b) (bb : a*b ∣ B)
    (left : B+a*b ≤ W) :
    Span a b (offset B (profile H (hor.band H W) (ver.band H W))) (col W H) 0 := by
  let U := hor.level H
  let V := ver.level H
  have hb : 0<b := by omega
  have hu : U<a*b := by rw [mul_comm]; exact hor.lt _
  have hv : V<a*b := ver.lt _
  have wv : b∣V := ver.dv _
  have wu : a∣U := hor.dv _
  have pv : U+V ≡ H [MOD a*b] :=
    congruent_product ver.cop ((extra_mod wu V).trans (ver.mv H))
      ((add_neutral wv U).trans (hor.mv H))
  have area : U+V≤H := cap (by omega) pv
  have z : a*b ∣ H-U-V := by
    rw [Nat.sub_sub]
    exact (Nat.modEq_iff_dvd' area).mp pv
  have small : b≤a*b := by simpa only [one_mul] using Nat.mul_le_mul_right b (show 1≤a from a0)
  have q1 := Span.wide (x:=B+W%b) (y:=W) wu (by have := Nat.mod_lt W hb; omega)
    (phase_mod (dvd_trans (dvd_mul_left b a) bb) W)
  have q2 := Span.tall (x:=B+W%a) (y:=W) wv (by have := Nat.mod_lt W a0; omega)
    (phase_mod (dvd_trans (dvd_mul_right a b) bb) W)
  have sol := (q1.stack q2).stack (Span.free a0 hb ver.cop z left)
  rw [join_col,join_col,show U+V+(H-U-V)=H by omega] at sol
  simpa only [Axis.band,profile,offset,List.map_append,List.map_replicate,
    List.length_replicate,col,add_zero,U,V] using sol

#print axioms mergeTrail
#print axioms stage
#print axioms start_stage
#print axioms finish_stage
end PalletLoading.Fronts


/-! Arithmetic for the synchronized column lists. Products at either
modulus are calculated before rounding to the area congruence. -/
namespace PalletLoading.Fronts
open Lines

variable {W H m a b K D F R S n : ℕ}

structure Choice (W H m : ℕ) where
  neg : Bool
  D : ℕ
  F : ℕ
  d : D<m
  f : F<m
  width : target m neg D ≡ W [MOD m]
  height : mainHeight m H F neg
  cost : D*F=bar W H m
  residue : D*F ≡ W*H [MOD m]
  short : D+F≤m

private theorem opposite (hm : 0<m) (t : ℕ) : t+(m-t%m) ≡ 0 [MOD m] := by
  have r := (Nat.mod_modEq t m).symm.add_right (m-t%m)
  rw [Nat.add_sub_of_le (Nat.mod_lt t hm).le] at r
  exact r.trans (by simp [Nat.ModEq])

private theorem prod_neg (h : W+D ≡ 0 [MOD m]) (k : H+F ≡ 0 [MOD m]) :
    D*F ≡ W*H [MOD m] := by
  have f : D*H+D*F ≡ 0 [MOD m] := by
    simpa only [mul_add,mul_zero] using k.mul_left D
  have g : D*H+W*H ≡ 0 [MOD m] := by
    rw [add_comm]
    simpa only [add_mul,zero_mul] using h.mul_right H
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (D*H)) (f.trans g.symm)

theorem exists_choice (hm : 0<m) (W H : ℕ) : Nonempty (Choice W H m) := by
  have x := Nat.mod_lt W hm
  have y := Nat.mod_lt H hm
  have test : W%m*(H%m) ≤ (m-W%m)*(m-H%m) ↔ W%m+H%m≤m := by
    have e : (m-W%m)*(m-H%m)+m*(W%m+H%m)=m*m+W%m*(H%m) := by
      have u := Nat.sub_add_cancel x.le
      have v := Nat.sub_add_cancel y.le
      linarith only [congrArg (fun z => z*m) u,
        congrArg (fun z => z*(m-W%m)) v,congrArg (fun z => z*(H%m)) u]
    constructor
    · intro q
      exact Nat.le_of_mul_le_mul_left (by omega : m*(W%m+H%m) ≤ m*m) hm
    · intro q
      have := Nat.mul_le_mul_left m q
      omega
  by_cases ps : W%m*(H%m) ≤ (m-W%m)*(m-H%m)
  · exact ⟨⟨false,W%m,H%m,x,y,Nat.mod_modEq _ _,Nat.mod_modEq _ _,
      (min_eq_left ps).symm,(Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _), test.mp ps⟩⟩
  have rx : 0<W%m := by
    by_contra! bad
    rw [show W%m=0 by omega,zero_mul] at ps
    exact ps (Nat.zero_le _)
  have ry : 0<H%m := by
    by_contra! bad
    rw [show H%m=0 by omega,mul_zero] at ps
    exact ps (Nat.zero_le _)
  have rwid : target m true (m-W%m) ≡ W [MOD m] := by
    change m-(m-W%m) ≡ W [MOD m]
    rw [show m-(m-W%m)=W%m by omega]
    exact Nat.mod_modEq _ _
  have ns := mt test.mpr ps
  exact ⟨⟨true,m-W%m,m-H%m,by omega,by omega,rwid,opposite hm H,
    (min_eq_right (le_of_not_ge ps)).symm,prod_neg (opposite hm W) (opposite hm H),by omega⟩⟩

theorem rounded (ha : 0<a) (hab : a<b)
    (feas : n*(a*b)+max (bar W H a) (bar W H b) ≤ W*H) :
    ∃ K, max (bar W H a) (bar W H b) ≤ K ∧
      K < max (bar W H a) (bar W H b) + a*b ∧
      K ≡ W*H [MOD a*b] ∧ K+n*(a*b) ≤ W*H := by
  let M := max (bar W H a) (bar W H b)
  let r := W*H - (n*(a*b)+M)
  have e : M+r+n*(a*b)=W*H := by
    rw [show M+r+n*(a*b)=n*(a*b)+M+r by ring]
    exact Nat.add_sub_of_le feas
  have h := Nat.mod_lt r (Nat.mul_pos ha (show 0<b by omega))
  refine ⟨M+r%(a*b),Nat.le_add_right ..,Nat.add_lt_add_left h M,?_,?_⟩
  · have eq := (add_neutral (dvd_mul_left (a*b) n) (M+r)).symm
    rw [e] at eq
    exact ((Nat.mod_modEq r _).add_left M).trans eq
  · have bd := Nat.mod_le r (a*b)
    omega

/-- Reserve columns in whole groups. It suffices to take the two
heights in reverse order as the respective numbers of columns. -/
private theorem reserve (ha : 0<a) (d : D<b) (s : S<a) (r : R<a) (F : ℕ) :
    ∃ u v z X Y, u<a ∧ v<a ∧ z≤b ∧ u*F=v*S ∧ u*z+X=D ∧ v*z+Y=R ∧
      u+v+Y≤S+R ∧ (F=0 ∨ X<a ∨ Y*S≤a*F) := by
  by_cases f0 : F=0
  · exact ⟨0,0,0,D,R,ha,ha,Nat.zero_le _,by simp,by simp,by simp,by omega,Or.inl f0⟩
  by_cases s0 : S=0
  · refine ⟨0,0,0,D,R,ha,ha,Nat.zero_le _,by simp,by simp,by simp,by omega,?_⟩
    right;right; simp [s0]
  by_cases fh : a≤F
  · refine ⟨0,0,0,D,R,ha,ha,Nat.zero_le _,by simp,by simp,by simp,by omega,?_⟩
    exact Or.inr (Or.inr (Nat.mul_le_mul r.le (le_trans s.le fh)))
  let z := min (D/S) (R/F)
  have sz : S*z≤D := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : S>0)).mp (min_le_left ..)
  have fz : F*z≤R := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : F>0)).mp (min_le_right ..)
  have z0 : z≤S*z := by
    simpa only [one_mul] using Nat.mul_le_mul_right z (show 1≤S by omega)
  by_cases zc : z=0
  · refine ⟨0,0,0,D,R,ha,ha,Nat.zero_le _,by simp,by simp,by simp,by omega,?_⟩
    right
    have zz : D/S=0 ∨ R/F=0 := by
      rcases le_total (D/S) (R/F) with q|q
      · exact Or.inl ((min_eq_left q).symm.trans zc)
      · exact Or.inr ((min_eq_right q).symm.trans zc)
    rcases zz with left|right
    · have k := Nat.div_add_mod D S
      rw [left,mul_zero] at k
      have := Nat.mod_lt D (show 0<S by omega)
      left; omega
    · have k := Nat.div_add_mod R F
      rw [right,mul_zero] at k
      have := Nat.mod_lt R (show 0<F by omega)
      right
      rw [mul_comm a]
      exact Nat.mul_le_mul (by omega) s.le
  have fit : F≤F*z := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zc)
  refine ⟨S,F,z,D-S*z,R-F*z,s,by omega,by omega,mul_comm ..,
    Nat.add_sub_of_le sz,Nat.add_sub_of_le fz,by omega,Or.inr ?_⟩
  rcases le_total (D/S) (R/F) with h|h
  · left
    rw [show z=D/S from min_eq_left h]
    have := Nat.div_add_mod D S
    have := Nat.mod_lt D (by omega : S>0)
    omega
  · right
    rw [show z=R/F from min_eq_right h,mul_comm a]
    have := Nat.div_add_mod R F
    have := Nat.mod_lt R (by omega : F>0)
    exact Nat.mul_le_mul (by omega) s.le

private theorem skim (ha : 0<a) (X : ℕ) :
    ∃ G x, G+x=X ∧ a ∣ G ∧ x<2*a ∧ (G=0 ∨ a≤x) := by
  have q := Nat.div_add_mod X a
  have r := Nat.mod_lt X ha
  by_cases h : X/a=0
  · rw [h,mul_zero,zero_add] at q
    exact ⟨0,X,zero_add _,dvd_zero _,by omega,Or.inl rfl⟩
  have k : a*(X/a)=a*(X/a-1)+a := by
    have e : X/a = X/a-1+1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero h) |>.symm
    exact (congrArg (fun k => a*k) e).trans
      (show a*(X/a-1+1) = a*(X/a-1)+a by rw [mul_add,mul_one])
  exact ⟨a*(X/a-1),a+X%a,by omega,dvd_mul_right ..,by omega,Or.inr (by omega)⟩

structure Pieces (a b D F R S K : ℕ) where
  G : ℕ
  z : ℕ
  u : ℕ
  v : ℕ
  x : ℕ
  y : ℕ
  h : ℕ
  k : ℕ
  fst : a ∣ G
  width : z≤b
  hor : G+u*z+x=D
  ver : v*z+y=R
  reserved : u*F=v*S
  tail : x*F+h*b=y*S+k
  turn : k ≡ 0 [MOD a]
  total : G*F+z*(u*F)+(x*F+h*b)=K
  count : 4*(1+(u+v)+(x+h+y))<17*a

theorem split_lists (ha : 0<a) (ab : a<b)
    (hor : Choice W H b) (ver : Choice W H a)
    (lo : max (bar W H a) (bar W H b)≤K)
    (hi : K<max (bar W H a) (bar W H b)+a*b)
    (wk : K ≡ W*H [MOD a*b]) :
    Nonempty (Pieces a b hor.D hor.F ver.D ver.F K) := by
  rw [← ver.cost,← hor.cost] at lo hi
  obtain ⟨u,v,z,X,Y,l1,l2,w,uv,ux,vy,tiny,small⟩ := reserve ha hor.d ver.f ver.d hor.F
  obtain ⟨G,x,whole,div,bd,test⟩ := skim ha X
  have gx : G+u*z+x=hor.D := by omega
  have reserve_area : z*(u*hor.F)=z*(v*ver.F) := by rw [uv]
  have charge : G*hor.F+ver.D*ver.F ≤ K := by
    rcases test with e|e
    · rw [e,zero_mul,zero_add]
      exact le_trans (le_max_left ..) lo
    rcases small with f|q|q
    · rw [f,mul_zero,zero_add]
      omega
    · omega
    have big := le_trans q (Nat.mul_le_mul_right hor.F e)
    have cr : G*hor.F+ver.D*ver.F = (G+u*z)*hor.F+Y*ver.F := by
      rw [← vy,add_mul,add_mul]
      have eq : v*z*ver.F=u*z*hor.F := by
        rw [mul_comm v z,mul_assoc,mul_comm u z,mul_assoc,reserve_area]
      rw [eq]
      ring
    rw [cr]
    exact le_trans (Nat.add_le_add_left big _) (by
      rw [← add_mul,gx]
      exact le_trans (le_max_right ..) lo)
  have ba : a ∣ a*b := dvd_mul_right _ _
  have bb : b ∣ a*b := dvd_mul_left _ _
  have e1 := (Nat.ModEq.of_dvd bb wk).trans hor.residue.symm
  have e2 := (Nat.ModEq.of_dvd ba wk).trans ver.residue.symm
  have ll : hor.D*hor.F≤K := le_trans (le_max_right ..) lo
  have di : b ∣ K-hor.D*hor.F := (Nat.modEq_iff_dvd' ll).mp e1.symm
  obtain ⟨h,dh⟩ := di
  have eqh : hor.D*hor.F+h*b=K := by rw [mul_comm h b,← dh];omega
  let k := K - (G*hor.F+ver.D*ver.F)
  have eqk : G*hor.F+ver.D*ver.F+k=K := Nat.add_sub_of_le charge
  have eq2 := (extra_mod (dvd_mul_of_dvd_left div hor.F) (ver.D*ver.F)).trans e2.symm
  have kr : k ≡ 0 [MOD a] := by
    have := (Nat.modEq_iff_dvd' charge).mp eq2
    change k%a=0%a
    rw [Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd this
  have total : G*hor.F+z*(u*hor.F)+(x*hor.F+h*b)=K := by
    rw [← eqh, ← gx]
    ring
  have tail : x*hor.F+h*b=Y*ver.F+k := by
    have t : G*hor.F+z*(u*hor.F)+(Y*ver.F+k)=K := by
      rw [reserve_area,← eqk,← vy]
      ring
    exact Nat.add_left_cancel (total.trans t.symm)
  have sm := ver.short
  have quad : 4*(ver.D*ver.F) ≤ a*b := by
    have s := Nat.mul_le_mul sm (le_trans sm ab.le)
    have tr : ((ver.D:ℤ)+ver.F)*((ver.D:ℤ)+ver.F) ≤ (a:ℤ)*b := by exact_mod_cast s
    have q : 4*((ver.D:ℤ)*ver.F) ≤ (a:ℤ)*b := by
      linarith only [tr,sq_nonneg ((ver.D:ℤ)-ver.F)]
    exact_mod_cast q
  have hs : 4*h<5*a := by
    by_contra! high
    have hh := Nat.mul_le_mul_right b high
    rw [mul_assoc,mul_assoc] at hh
    omega
  exact ⟨⟨G,z,u,v,x,Y,h,k,div,w,gx,vy,uv,tail,kr,total,by omega⟩⟩

#print axioms exists_choice
#print axioms rounded
#print axioms split_lists
end PalletLoading.Fronts


/-! Exact real packing in the long-strip range. -/
namespace PalletLoading.Fronts
open Regions Lines

variable {a b W H K n : ℕ}

private theorem sum_cols (r h : ℕ) : (List.replicate r h).sum = r*h := by
  simp

private theorem major_step (ha : 0<a) (ab : a<b)
    (hh : a*b+2*conductor a b≤H) (first : Choice W H b) (second : Choice W H a)
    (z : Pieces a b first.D first.F second.D second.F K)
    (A : Axis b a) (V : Axis a b) :
    ∃ i, i≤z.u+z.v ∧
    Span a b (offset (7*(a*b)) (profile H
        (A.band H (target b first.neg z.G)) (V.band H 0)))
      (offset (7*(a*b)+i*(7*(a*b))) (profile H
        (A.band H (target b first.neg (z.G+z.u*z.z)))
        (V.band H (target a second.neg (z.v*z.z))))) (z.z*(z.u*first.F)) := by
  have p := primary A first.height z.G z.u z.z (by have := z.hor; have := first.d; omega)
  have q := primary V second.height 0 z.v z.z (by have := z.ver; have := second.d; omega)
  rw [zero_add] at q
  have q' := q.change (target_zero a second.neg).symm (Nat.ModEq.refl _)
  have eq : (List.replicate z.u first.F).sum=(List.replicate z.v second.F).sum := by
    rw [sum_cols,sum_cols,z.reserved]
  have limit : ∀ d∈List.replicate z.u first.F,d≤b := by
    intro d hd
    rw [(List.mem_replicate.mp hd).2]
    exact first.f.le
  have a1 := stage ha ab hh (dvd_mul_left _ 7) z.width eq limit p q'
  simp only [List.length_replicate,sum_cols] at a1
  obtain ⟨i,ci,qf⟩ := a1
  exact ⟨i,by omega,qf⟩

private theorem final_step (ha : 0<a) (ab : a<b)
    (hh : a*b+2*conductor a b≤H) (first : Choice W H b) (second : Choice W H a)
    (z : Pieces a b first.D first.F second.D second.F K)
    (A : Axis b a) (V : Axis a b) {B : ℕ} (base : a*b ∣ B) :
    ∃ j, j≤z.x+z.h+z.y ∧
    Span a b (offset B (profile H (A.band H (target b first.neg (z.G+z.u*z.z)))
         (V.band H (target a second.neg (z.v*z.z)))))
      (offset (B+j*(7*(a*b))) (profile H (A.band H W) (V.band H W)))
      (z.x*first.F+z.h*b) := by
  have p := primary A first.height (z.G+z.u*z.z) z.x 1 (by
    rw [mul_one,z.hor];exact first.d.le)
  have q := primary V second.height (z.v*z.z) z.y 1 (by
    rw [mul_one,z.ver];exact second.d.le)
  rw [mul_one,z.hor] at p
  rw [mul_one,z.ver] at q
  have pm := p.change (Nat.ModEq.refl _) first.width.symm
  have qm := q.change (Nat.ModEq.refl _) second.width.symm
  have ph := pm.concat (A.returns H 1 W (f:=b) (by simp [Nat.ModEq]) z.h)
  have qv := qm.concat (V.returns H 1 W z.turn 1)
  have eq : (List.replicate z.x first.F ++ List.replicate z.h b).sum =
      (List.replicate z.y second.F ++ List.replicate 1 z.k).sum := by
    rw [List.sum_append,List.sum_append,sum_cols,sum_cols,sum_cols,sum_cols,one_mul,z.tail]
  have lim : ∀ d∈List.replicate z.x first.F ++ List.replicate z.h b,d≤b := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · rw [(List.mem_replicate.mp h).2];exact first.f.le
    · rw [(List.mem_replicate.mp h).2]
  have fit := stage ha ab hh base (by omega : 1≤b) eq lim ph qv
  simp only [List.sum_append,List.length_append,List.length_replicate,sum_cols,one_mul] at fit
  obtain ⟨i,ci,qf⟩ := fit
  exact ⟨i,by omega,qf⟩

theorem long_build (ha : 0<a) (ab : a<b) (cop : a.Coprime b)
    (hh : a*b+2*conductor a b≤H) (ww : 30*a*(a*b)≤W)
    (lo : max (bar W H a) (bar W H b) ≤ K)
    (hi : K < max (bar W H a) (bar W H b)+a*b)
    (wk : K ≡ W*H [MOD a*b]) : Build W H a b K := by
  have hb : 0<b := by omega
  let A : Axis b a := ⟨hb,ha,cop.symm⟩
  let V : Axis a b := ⟨ha,hb,cop⟩
  obtain ⟨first⟩ := exists_choice hb W H
  obtain ⟨second⟩ := exists_choice ha W H
  obtain ⟨z⟩ := split_lists ha ab first second lo hi wk
  have step0 := start_stage ha ab hh A V
    (by have := z.hor;have := first.d; omega : z.G≤b) first.f.le z.fst first.height
  obtain ⟨i,ci,step1⟩ := major_step ha ab hh first second z A V
  let p := a*b
  have d0 : p ∣ 7*p := dvd_mul_left _ _
  have db : p ∣ 7*p+i*(7*p) := dvd_add d0 (dvd_mul_of_dvd_right d0 _)
  obtain ⟨j,cj,step2⟩ := final_step ha ab hh first second z A V db
  have lim : (7*p+i*(7*p)+j*(7*p))+p ≤ W := by
    calc
      _ = (7+(i+j)*7+1)*p := by ring
      _ ≤ 30*a*p := Nat.mul_le_mul_right _ (by have := z.count; omega)
      _ ≤ W := ww
  have last := finish_stage ha ab hh A V (dvd_add db (dvd_mul_of_dvd_right d0 j)) lim
  have joint := (((step0.next step1).next step2).finish last).sound
  rw [z.total] at joint
  exact joint

theorem long_exact (ha : 0<a) (ab : a<b) (cop : a.Coprime b)
    (hh : a*b+2*conductor a b≤H) (ww : 30*a*(a*b)≤W) :
    RealPacks W H a b n ↔ n*(a*b)+max (bar W H a) (bar W H b) ≤ W*H := by
  have hb : 0<b := by omega
  constructor
  · intro g
    have y := upper g hb
    have x := upper (flip_tiles g) ha
    rw [mul_comm b a] at x
    omega
  · intro good
    obtain ⟨K,lo,hi,wk,area⟩ := rounded ha ab good
    have u := long_build ha ab cop hh ww lo hi wk
    exact u.round ha hb (by have := Nat.mul_pos ha hb; omega)

private theorem reflect (g : RealPacks W H a b n) : RealPacks H W a b n := by
  rw [real_iff_nat] at g ⊢
  obtain ⟨w,h,x,y,d,f,s⟩ := g
  refine ⟨h,w,y,x,?_,fun i => (f i).symm,?_⟩
  · intro i
    rcases d i with r|r
    · exact Or.inr r.symm
    · exact Or.inl r.symm
  · intro i j ne
    have := s i j ne
    omega

theorem sorted_iff :
    RealPacks W H a b n ↔ RealPacks (max W H) (min W H) (min a b) (max a b) n := by
  have sides : RealPacks W H a b n ↔ RealPacks W H (min a b) (max a b) n := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]
      exact ⟨flip_tiles,flip_tiles⟩
  refine sides.trans ?_
  rcases le_total W H with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨reflect,reflect⟩
  · rw [min_eq_right h,max_eq_left h]

theorem original {A B u v : ℕ} (hu : 0<u) (hv : 0<v) (n : ℕ) :
    let g := u.gcd v
    let a := min (u/g) (v/g)
    let b := max (u/g) (v/g)
    let W := max (A/g) (B/g)
    let H := min (A/g) (B/g)
    a<b → a*b+2*conductor a b≤H → 30*a*(a*b)≤W →
    (RealPacks A B u v n ↔ n*(a*b)+max (bar W H a) (bar W H b)≤W*H) := by
  let g := u.gcd v
  have up : 0<u/g := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v))
    (Nat.gcd_pos_of_pos_left v hu)
  have vp : 0<v/g := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v))
    (Nat.gcd_pos_of_pos_left v hu)
  have c : (u/g).Coprime (v/g) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left v hu)
  have d : (min (u/g) (v/g)).Coprime (max (u/g) (v/g)) := by
    rcases le_total (u/g) (v/g) with l|l
    · rw [min_eq_left l,max_eq_right l]
      exact c
    · rw [min_eq_right l,max_eq_left l]
      exact c.symm
  dsimp only
  intro lt hh ww
  exact (normalize_gcd hu).trans
    (sorted_iff.trans (long_exact (lt_min up vp) lt d hh ww))

#print axioms original
#print axioms long_build
#print axioms long_exact
end PalletLoading.Fronts
