import Rectangle

/-! In a putative binary solution on an odd by even box of volume
twice an odd number, the second mask is the first reflected in the
odd coordinate, up to complementation. -/
namespace OddRectangle
open Polynomial
noncomputable section
set_option maxHeartbeats 1800000
local notation "F" => ZMod 2

theorem cancel {K : Type*} [Ring K] (h : (2:K)=0) (x : K) : x+x=0 := by
  rw [←two_mul,h,zero_mul]

theorem toggle {K : Type*} [Ring K] (h : (2:K)=0) {a b c : K}
    (e : a+b=c) : a=c+b := by
  rw [←e,add_assoc,cancel h,add_zero]

theorem single (v : F) : v=0 ∨ v=1 := by
  have t : ∀ w : F, w=0 ∨ w=1 := by decide +kernel
  exact t v

theorem interval_flip (d : ℕ) : reflect d (interval (d+1))=interval (d+1) := by
  ext i
  rw [coeff_reflect,coeff_interval,coeff_interval]
  by_cases h : i≤d
  · rw [revAt_le h,if_pos (by omega),if_pos (by omega)]
  · simp [revAt,h]

theorem swap {s t sx tx : Box} {c : ℕ} {e : R}
    (rs : ∀ l, sx.coeff l=reflect (2*c) (s.coeff l))
    (rt : ∀ l, tx.coeff l=reflect (2*c) (t.coeff l))
    (h : t+sx=C (interval (2*c+1))*rise e) :
    tx+s=C (interval (2*c+1))*rise e := by
  ext l : 1
  have v := congrArg (fun w : Box => w.coeff l) h
  dsimp only at v
  rw [coeff_add,rs,coeff_C_mul,rise,coeff_map] at v
  rw [coeff_add,rt,coeff_C_mul,rise,coeff_map]
  have z := congrArg (reflect (2*c)) v
  have inv : reflect (2*c) (reflect (2*c) (s.coeff l))=s.coeff l := by
    ext i
    simp only [coeff_reflect,revAt_invol]
  rw [reflect_add,inv] at z
  rcases single (e.coeff l) with he|he
  · rw [he,map_zero,mul_zero] at z ⊢
    rw [z]
    ext i; rw [coeff_reflect,coeff_zero,coeff_zero]
  · rw [he,map_one,mul_one] at z ⊢
    rwa [interval_flip] at z

theorem symmetric {s t sx tx : Box} {c q : ℕ} {e : R}
    (hs : ∀ l, l≤q → s.coeff (q-l)+sx.coeff l=interval (2*c+1))
    (ht : ∀ l, l≤q → t.coeff (q-l)+tx.coeff l=interval (2*c+1))
    (h : t+sx=C (interval (2*c+1))*rise e)
    (g : tx+s=C (interval (2*c+1))*rise e) (l : ℕ) (hl : l≤q) :
    e.coeff (q-l)=e.coeff l := by
  have a := congrArg (fun w : Box => w.coeff (q-l)) h
  have b := congrArg (fun w : Box => w.coeff l) g
  simp only [coeff_add,coeff_C_mul,rise,coeff_map] at a b
  apply C_injective (R:=F)
  apply mul_left_cancel₀ (interval_ne (2*c))
  rw [←a,←b,toggle twoR (ht l hl)]
  have d:=hs (q-l) (by omega)
  rw [show q-(q-l)=l by omega,add_comm] at d
  rw [toggle twoR d]
  calc
    _ = (interval (2*c+1)+interval (2*c+1))+
        (tx.coeff l+s.coeff l) := by ac_rfl
    _ = _ := by rw [cancel twoR,zero_add]

def intersect (s t v : Box) : Prop :=
  ∀ l i, (v.coeff l).coeff i=(s.coeff l).coeff i*(t.coeff l).coeff i

theorem partial_intersection {s t sx tx v vx : Box} {c : ℕ} {e : R}
    (ds : ∀ l, (s.coeff l).natDegree≤2*c)
    (dx : ∀ l, (sx.coeff l).natDegree≤2*c)
    (a : intersect s t v) (b : intersect sx tx vx)
    (h : t+sx=C (interval (2*c+1))*rise e)
    (g : tx+s=C (interval (2*c+1))*rise e)
    (l : ℕ) :
    (v+vx).coeff l=C (e.coeff l)*(s+sx).coeff l := by
  ext i
  rw [coeff_add,coeff_add,a,b,coeff_C_mul,coeff_add,coeff_add]
  by_cases w : i≤2*c
  · have e1 := congrArg (fun z : Box => (z.coeff l).coeff i) h
    have e2 := congrArg (fun z : Box => (z.coeff l).coeff i) g
    simp only [coeff_add,rise,coeff_C_mul,coeff_map,coeff_mul_C,
      coeff_interval,if_pos (show i<2*c+1 by omega),one_mul] at e1 e2
    rw [toggle two e1,toggle two e2]
    calc
      _ = ((s.coeff l).coeff i*(sx.coeff l).coeff i+
          (s.coeff l).coeff i*(sx.coeff l).coeff i) +
          e.coeff l*((s.coeff l).coeff i+(sx.coeff l).coeff i) := by ring
      _ = _ := by rw [cancel two,zero_add]
  · rw [coeff_eq_zero_of_natDegree_lt ((ds l).trans_lt (by omega : 2*c < i)),
        coeff_eq_zero_of_natDegree_lt ((dx l).trans_lt (by omega : 2*c < i))]
    ring

theorem independent {s t sx tx v vx : Box} {a b : Box} {c : ℕ} {e : R}
    (h : t+sx=C (interval (2*c+1))*rise e)
    (g : tx+s=C (interval (2*c+1))*rise e)
    (prod : s*t=C (interval (2*c+1))*(a*v)+b)
    (flip : sx*tx=C (interval (2*c+1))*(a*vx)+b) :
    a*(v+vx)=rise e*(s+sx) := by
  let z:=C (interval (2*c+1))
  have nz : z≠0 := C_ne_zero.mpr (interval_ne _)
  apply mul_left_cancel₀ nz
  calc
    _ = (z*(a*v)+b)+(z*(a*vx)+b) := by
      rw [add_add_add_comm,cancel twoB,add_zero,←mul_add,←mul_add]
    _ = s*t+sx*tx := by rw [prod,flip]
    _ = (t+sx)*s+(tx+s)*sx := by
      rw [add_mul,add_mul,add_add_add_comm,mul_comm sx s,cancel twoB,add_zero,
        mul_comm t,mul_comm tx]
    _ = _ := by rw [h,g]; unfold z; ring

private theorem at_roots {K : Type*} [CommRing K] [IsDomain K] (f : R →+* K)
    {c q : ℕ} (root : f (interval (2*c+1))=0) (ho : q%2=1)
    {s t sx w y : Box} {e k : R}
    (s1 : eval 1 s=X^c) (t1 : eval 1 t=X^c)
    (pair : s*t=C (interval (2*c+1))*w+C (X^(2*c):R)*X^q)
    (h : t+sx=C (interval (2*c+1))*rise e)
    (sym : ∀ l, l≤q → e.coeff (q-l)=e.coeff l)
    (link : ∀ l, y.coeff l=C (e.coeff l)*(s+sx).coeff l)
    (prod : rise k * y = rise e * (s+sx)) :
    e=0 ∨ e=k := by
  have nonzero : f X≠0 := by
    intro d
    have a := congrArg f (geometric (2*c+1))
    simp [root,d] at a
  obtain ⟨i,j,d,si,tj⟩ := fibres f root s1 t1 pair
  have eij : i≠j := by omega
  have ei : e.coeff i=e.coeff j := by
    have temp:=sym j (by omega)
    rwa [show q-j=i by omega] at temp
  have x := congrArg (fun z : Box => z.map f) h
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,root,
    map_zero,zero_mul] at x
  have mk : (2:K)=0 := by
    have t:=congrArg f twoR
    rw [map_ofNat,map_zero] at t
    exact t
  have x' : sx.map f=t.map f := by
    rw [add_comm] at x
    have t:=toggle (show (2:K[X])=0 by
      have t' := congrArg (C : K →+* K[X]) mk
      rw [map_ofNat,map_zero] at t'; exact t') x
    rwa [zero_add] at t
  have z : (s+sx).map f=C (f (X^c)) * X^i+C (f (X^c))*X^j := by
    rw [Polynomial.map_add,x',si,tj]
  have nz : (s+sx).map f≠0 := by
    intro zero
    have t:=congrArg (fun u : K[X] => u.coeff i) (z.symm.trans zero)
    dsimp only at t
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,
      if_neg eij,add_zero,coeff_zero,map_pow] at t
    exact pow_ne_zero _ nonzero t
  have part : y.map f=C (f (C (e.coeff i))) * (s+sx).map f := by
    ext l
    rw [coeff_C_mul,coeff_map,link,map_mul]
    by_cases cond : l=i ∨ l=j
    · rw [coeff_map]
      rcases cond with rfl|rfl
      · rfl
      · rw [ei]
    · have van : ((s+sx).map f).coeff l=0 := by
        rw [z,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
          if_neg (not_or.mp cond).1,if_neg (not_or.mp cond).2,add_zero]
      rw [van,mul_zero]
      rw [coeff_map] at van
      rw [van,mul_zero]
  have a:=congrArg (fun u : Box => u.map f) prod
  simp only [Polynomial.map_mul,part,←mul_assoc] at a
  have eq:=mul_right_cancel₀ nz a
  have inj : Function.Injective (fun z : R => (rise z).map f) := by
    intro a b d
    ext l
    have u:=congrArg (fun v : K[X] => v.coeff l) d
    simp only [rise,coeff_map] at u
    rcases single (a.coeff l) with r|r <;> rcases single (b.coeff l) with t|t <;>
      simp [r,t] at u ⊢
  rcases single (e.coeff i) with u|u
  · left
    apply inj
    rw [u,map_zero,map_zero,map_zero,mul_zero] at eq
    simpa [rise] using eq.symm
  · right
    apply inj
    rw [u,map_one,map_one,map_one,mul_one] at eq
    exact eq.symm

structure Rectangle (c q : ℕ) (s t sx tx v vx : Box) : Prop where
  topS : s.natDegree ≤ q
  topT : t.natDegree ≤ q
  wideS : ∀ l, (s.coeff l).natDegree ≤ 2*c
  wideT : ∀ l, (t.coeff l).natDegree ≤ 2*c
  reflectS : ∀ l, sx.coeff l=reflect (2*c) (s.coeff l)
  reflectT : ∀ l, tx.coeff l=reflect (2*c) (t.coeff l)
  maskS : ∀ l, l≤q → s.coeff (q-l)+sx.coeff l=interval (2*c+1)
  maskT : ∀ l, l≤q → t.coeff (q-l)+tx.coeff l=interval (2*c+1)
  both : intersect s t v
  bothX : intersect sx tx vx
  prod : s*t=C (interval (2*c+1))*(rise (interval (q+1))*v)+C (X^(2*c):R)*X^q
  prodX : sx*tx=C (interval (2*c+1))*(rise (interval (q+1))*vx)+C (X^(2*c):R)*X^q

theorem offset_cases {s t sx tx v vx : Box} {c q : ℕ}
    (rec : Rectangle c q s t sx tx v vx) (hc : 0<c) (ho : q%2=1)
    (s1 : eval 1 s=X^c) (t1 : eval 1 t=X^c) :
    t+sx=0 ∨ t+sx=C (interval (2*c+1))*rise (interval (q+1)) := by
  have mir : ∀ l, l≤q →
      s.coeff (q-l)+reflect (2*c) (s.coeff l) = interval (2*c+1) :=
    fun l hl => by rw [←rec.reflectS l,rec.maskS l hl]
  have eq := offset s1 t1 rec.prod mir rec.wideS rec.wideT rec.topS rec.topT rec.reflectS
  have flip := swap rec.reflectS rec.reflectT eq
  have sy := symmetric rec.maskS rec.maskT eq flip
  have dx (l : ℕ) : (sx.coeff l).natDegree≤2*c := by
    rw [rec.reflectS,natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_reflect,show revAt (2*c) i=i by simp [revAt,not_le_of_gt hi]]
    exact coeff_eq_zero_of_natDegree_lt ((rec.wideS _).trans_lt hi)
  have pi := partial_intersection rec.wideS dx rec.both rec.bothX eq flip
  have indep := independent eq flip rec.prod rec.prodX
  have nonunit : ¬IsUnit (interval (2*c+1)) := by
    rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree (interval_ne _),interval_degree]
    simp [Nat.ne_of_gt hc]
  obtain ⟨p,hp,dp⟩ := WfDvdMonoid.exists_irreducible_factor nonunit (interval_ne _)
  let I : Ideal R := Ideal.span {p}
  have inst : I.IsPrime := (Ideal.span_singleton_prime hp.prime.ne_zero).mpr hp.prime
  let f := Ideal.Quotient.mk I
  have test (x : R) : f x=0 ↔ p ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rcases at_roots f ((test _).mpr dp) ho s1 t1 rec.prod eq sy pi indep with a|a
  · left; rw [a] at eq; simpa [rise] using eq
  · right; rwa [a] at eq

#print axioms offset_cases

end
end OddRectangle
