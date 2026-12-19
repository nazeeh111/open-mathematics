import MiddleSites

/-! One of the two cuts adjacent to the middle vacancy has no ending
horizontal tile. A height count nevertheless forces a drop there. -/
namespace PalletLoading.Phases
open Lines Finset
variable {u v W H n x l r i j h k : ℕ} {Z : Fin n → Box} {neg : Bool}

structure HighWall (u v k H : ℕ) (neg : Bool) : Prop where
  hu : 5≤u
  hv : 5≤v
  cop : u.Coprime v
  hk : 0<k
  small : 3*k<u
  slope : v*k+(if neg then 1 else 0) ≡ (if neg then 0 else 1) [MOD u]
  wall : H+(if neg then 1 else 0)=(3*u-4*k)*v+(if neg then 0 else 1)

theorem HighWall.ne (d : HighWall u v k H neg) : u≠v := by
  intro h
  have e : u.gcd v=1 := d.cop
  rw [← h,Nat.gcd_self] at e
  have := d.hu
  omega

theorem HighWall.rate (d : HighWall u v k H neg) :
    v*(u-3*k) ≡ H [MOD u] := by
  have := d.hu
  have limit := d.small
  have eq : 3*u-4*k = u-3*k+(2*u-k) := by omega
  have w := d.wall
  rw [eq,add_mul,mul_comm (u-3*k)] at w
  have h := d.slope
  apply Nat.ModEq.add_right_cancel' ((if neg then 1 else 0)+v*k)
  calc
    _ ≡ v*(u-3*k)+(if neg then 0 else 1) [MOD u] := by
      rw [add_comm (if neg then 1 else 0)]
      exact h.add_left _
    _ ≡ v*(u-3*k)+(if neg then 0 else 1)+(2*u)*v [MOD u] := by
      have e := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left u 2) v)
      simpa only [add_zero] using e.symm.add_left (v*(u-3*k)+(if neg then 0 else 1))
    _ = _ := by
      have e : (2*u-k)*v+v*k=(2*u)*v := by
        rw [mul_comm v k,← add_mul,Nat.sub_add_cancel (by omega)]
      omega

theorem HighWall.height_limit (d : HighWall u v k H neg) :
    H<v*(3*u-3*k) := by
  have w := d.wall
  have := d.hv
  have := d.hu
  have lim := d.small
  have more := Nat.le_mul_of_pos_right v d.hk
  rw [show 3*u-3*k=3*u-4*k+k by omega,mul_add,mul_comm v (3*u-4*k)]
  cases neg <;> simp only [Bool.false_eq_true,if_true,if_false] at w <;> omega

theorem HighWall.profile (d : HighWall u v k H neg)
    (g : Good Z W H u v) (hx : x<W) (hi : 1≤i) (li : i≤2)
    (emp : holes (missing Z W H) x=0)
    (en : enters (missing Z W H) x u 0=(if neg then i else 0))
    (out : exits (missing Z W H) x u 0=(if neg then 0 else i)) :
    count Z x u=2*u-3*k ∧ phase Z x u 0=u-3*k+k*i ∧ count Z x v<v := by
  have hu := d.hu
  have hv := d.hv
  have c := at_column g d.ne hx
  rw [emp,add_zero] at c
  have whole := Nat.ModEq.cancel_left_of_coprime d.cop (c.trans d.rate.symm)
  have j := prefix_law g d.ne hx 0
  rw [en,out,show atPhase u 0 0=1 by simp [atPhase],mul_one] at j
  have q : v*(u-3*k+k*i)+(if neg then i else 0) ≡ H+(if neg then 0 else i) [MOD u] := by
    rw [mul_add,add_assoc]
    have t := d.slope.mul_right i
    rw [add_mul,mul_assoc v k] at t
    apply d.rate.add
    cases neg <;> simpa using t
  have ph := Nat.ModEq.cancel_left_of_coprime d.cop (Nat.ModEq.add_right_cancel'
    (if neg then i else 0) (j.trans q.symm))
  have le := phase_le Z x u 0
  have eq := height g d.ne hx
  have bnd : count Z x u<3*u-3*k := by
    by_contra! over
    have h := Nat.mul_le_mul_left v over
    have := d.height_limit
    omega
  have lim := d.small
  have lb : k≤k*i := Nat.le_mul_of_pos_right _ hi
  have ub := Nat.mul_le_mul_left k li
  rw [mul_comm k 2] at ub
  have kp := d.hk
  have pl := ph.symm.le_of_lt_add (by omega)
  have wl := whole.symm.add_le_of_lt (by omega)
  have wc : count Z x u=2*u-3*k := by
    have mod : count Z x u ≡ u-3*k+u [MOD u] := whole.trans
      (by simp [Nat.ModEq])
    have := mod.le_of_lt_add (by omega)
    omega
  have pc := ph.le_of_lt_add (by omega)
  refine ⟨wc,by omega,?_⟩
  by_contra! over
  have hl := Nat.mul_le_mul_left u over
  have e : v*(2*u-3*k)+u*v = v*(3*u-3*k) := by
    rw [mul_comm u v,← mul_add,show 2*u-3*k+u=3*u-3*k by omega]
  rw [wc] at eq
  have := d.height_limit
  omega

theorem HighWall.no_end (d : HighWall u v k H neg)
    (g : Good Z W H u v) (t : Triple (missing Z W H) u v W neg l x r)
    (le : count Z x v < v) :
    if neg then count Z x v ≤ count Z (x+1) v else
      count Z (x+1) v ≤ count Z (x+2) v := by
  have hx : x<W := by have := t.inside;omega
  obtain ⟨j,f,en,out,ne⟩ := t.horiz d.hv
  have g' : Good Z W H v u := by
    exact ⟨fun i => (g.dir i).symm,g.xL,g.yL,g.sep⟩
  have h := prefix_law g' d.ne.symm hx j
  rw [f,en,out,mul_zero,zero_add] at h
  have w : H+(if neg then 1 else 0) ≡ (if neg then 0 else 1) [MOD v] := by
    rw [d.wall]
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left v (3*u-4*k))).add_right
        (if neg then 0 else 1)
  have trav := Nat.ModEq.add_right_cancel' (if neg then 1 else 0) (h.trans w.symm)
  have sum := at_column g' d.ne.symm hx
  rw [t.missing.1,add_zero] at sum
  have same := Nat.ModEq.cancel_left_of_coprime d.cop.symm (trav.trans sum.symm)
  have val := same.eq_of_lt_of_lt (lt_of_le_of_lt (phase_le Z x v j) le) le
  have hv := d.hv
  cases neg <;> simp only [Bool.false_eq_true,if_true,if_false] at ne ⊢
  · have ds := distinct Z x v ne
    have keep := stable Z (Ne.symm (increment (x:=x+1) (m:=v) (by omega)))
    have p := goes Z (x+1) v
    rw [show x+1+1=x+2 by omega] at p keep
    omega
  · have ds := distinct Z x v ne
    have p := goes Z x v
    omega

theorem cannot (d : HighWall u v k H neg) (p : Pattern u v W H neg)
    (area : W*H=n*(u*v)+3) : ¬ RealPacks W H u v n := by
  intro fit
  obtain ⟨Z,g⟩ := integer_boxes fit
  obtain ⟨l,x,r,t⟩ := middle g d.hu d.hv (g.waste area) p
  have hx := t.inside
  obtain ⟨a,b,c⟩ := t.missing
  obtain ⟨i,j,kk,h⟩ := t.zones d.hu
  obtain ⟨total1,p1,low⟩ := d.profile g (x:=x) (i:=1) (by omega) le_rfl (by omega) a i j
  obtain ⟨total2,p2,_⟩ := d.profile g (i:=2) hx (by omega) le_rfl c kk h
  have stop := d.no_end g t low
  have cut := t.posM
  have one := height g d.ne (by omega : x<W)
  have mid := height g d.ne (by omega : x+1<W)
  have two := height g d.ne hx
  have hu := d.hu
  have hv := d.hv
  have more := Nat.le_mul_of_pos_right v d.hk
  rw [mul_one] at p1
  rw [mul_comm k 2] at p2
  cases neg <;> simp only [Bool.false_eq_true,if_false,if_true] at cut stop
  · have nz : (x+1)%u≠0 := by omega
    have er : (x+2)%u=0 := by
      rw [Nat.add_mod (x+1) 1,Nat.mod_eq_of_lt (by omega : 1<u),
        cut,show u-1+1=u by omega,Nat.mod_self]
    have mv := goes Z (x+1) u
    rw [show x+1+1=x+2 by omega,er] at mv
    have keep := stable Z nz
    have eq : count Z (x+2) u=count Z (x+1) u+k := by omega
    rw [eq,mul_add v] at two
    have := Nat.mul_le_mul_left u stop
    omega
  · have nz : (x+2)%u≠0 := by
      have nn := increment (x:=x+1) (m:=u) (by omega)
      rw [show x+1+1=x+2 by omega] at nn
      omega
    have mv := goes Z x u
    rw [cut] at mv
    have keep := stable Z nz
    rw [show x+1+1=x+2 by omega] at keep
    have eq : count Z (x+1) u=count Z x u+k := by omega
    rw [eq,mul_add v] at mid
    have := Nat.mul_le_mul_left u stop
    omega

#print axioms HighWall.no_end
#print axioms cannot
end PalletLoading.Phases
