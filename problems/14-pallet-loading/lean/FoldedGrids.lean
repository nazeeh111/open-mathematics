import GridFinish

/-! The sufficient bound with both period counts unbounded. -/

namespace PalletLoading.Staggered

variable {a b d s t q m K h z x r : ℕ}

/-- Drop the term for the positions already returned. -/
private theorem cost {S i e : ℕ}
    (side : b=d*a+1) (area : s*t=m*a+q) (span : s=q*i+S)
    (balance : x+z*b=i*t*d) (qp : 0<q) (lo : z<m/q)
    (cnt : e+total q (remaining m q z b)*a=q*i*t+S*(t*b)+q*x*a) :
    e=q*b := by
  have y := final_sum qp lo.le b
  have f := congrArg (· * a) y
  dsimp only at f
  rw [Nat.add_mul] at f
  have p := congrArg (fun w => q*w*a) balance
  dsimp only at p
  have r1 := congrArg (· * b) area
  dsimp only at r1
  rw [span] at r1
  rw [side] at r1 f p cnt ⊢
  ring_nf at r1 f p cnt ⊢
  omega

theorem period_choice (qp : 0<q) (cap : m≤q*d)
    (wide : 2≤K) (budget : m≤q*((K-1)*(h+1)+1)) :
    ∃ z, z≤h*(K-1) ∧ z≤d ∧ m≤q*(K+z) ∧ (z=0 ∨ q*(K-1+z)<m) := by
  let M := (m+q-1)/q
  have enough : m ≤ q*M := by
    have h := Nat.mod_lt (m+q-1) qp
    have e := Nat.div_add_mod (m+q-1) q
    unfold M
    omega
  have least (u : ℕ) (le : m≤q*u) : M ≤ u := by
    apply (Nat.div_le_iff_le_mul qp).2
    rw [Nat.mul_comm]
    omega
  refine ⟨M-K,?_,?_,?_,?_⟩
  · have v := least _ budget
    rw [Nat.mul_succ,Nat.mul_comm (K-1) h] at v
    omega
  · have := least _ cap
    omega
  · exact le_trans enough (Nat.mul_le_mul_left _ (by omega))
  · by_cases e : M≤K
    · exact Or.inl (by omega)
    right
    by_contra! l
    have := least _ l
    omega

theorem folded (side : b=d*a+1) (qp : 0<q) (qm : q≤m) (ta : t+q<a) (sa : s+q<a)
    (area : s*t=m*a+q) (cap : m≤q*d) (wide : 2≤K) (order : h+1≤K)
    (budget : m≤q*((K-1)*(h+1)+1)) (n : ℕ) :
    RealPacks ((K*a+t)*b) (((h+1)*a+s)*b) a b n ↔
      n≤((K*a+t)*b)*(((h+1)*a+s)*b)/(a*b) := by
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have st : m<t := by
    by_contra! bad
    have f := Nat.mul_le_mul_right a bad
    have g := Nat.mul_le_mul_right t (show s≤a by omega)
    rw [Nat.mul_comm t] at f
    omega
  have room : q*d≤b := by
    have := Nat.mul_le_mul_right d (show q≤a by omega)
    rw [Nat.mul_comm a d] at this
    omega
  obtain ⟨z,zr,zd,high,earlier⟩ := period_choice qp cap wide budget
  obtain ⟨r,hr,x,_,bal,start⟩ := returns qp (qm.trans st.le) (by omega) room side wide zd zr
  let i := turn a t z
  have top : z≤(K-1)*(K-1) := zr.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨S,span,seg,low⟩ :=
    finish_bounds (h:=i) (by omega) qp ta sa area wide qm top earlier rfl
  have segOk := finish_block side qp cap high low bal seg
  obtain ⟨e,L,p,ord,shape,hcnt⟩ := segOk.fill start
  have exactE : e=q*b := cost side area span bal qp low hcnt
  have wd : b ∣ t*b+K*b*a := dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have edge (j : ℕ) (hj : j<q) : b ∣ L j := by
    obtain ⟨k,_,eq⟩ := shape j hj
    rw [eq,remaining]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have rem : r*b+q*d≤(h+1)*b := by
    have z1 := Nat.mul_le_mul_right b hr
    rw [Nat.succ_mul]
    omega
  obtain ⟨w,fill⟩ := Nat.exists_eq_add_of_le rem
  have ready := p.top ord (dvd_mul_left _ _) wd edge (dvd_mul_left a w)
  have height : q*turn a t z*b+r*(a*b)+S*b+q*(d*a)+w*a = ((h+1)*a+s)*b := by
    calc
      _ = (r*b+q*d+w)*a+(q*i+S)*b := by dsimp [i];ring
      _ = _ := by rw [←fill,←span];ring
  rw [height,exactE,show t*b+K*b*a=(K*a+t)*b by ring] at ready
  exact ready.tight ap bp (Nat.mul_lt_mul_of_pos_right (by omega) bp)

theorem original_folded {A B U V g : ℕ} (gp : 0<g) (gu : g ∣ U) (gv : g ∣ V)
    (width : A/g=(K*a+t)*b) (height : B/g=((h+1)*a+s)*b)
    (short : U/g=a) (long : V/g=b) (side : b=d*a+1)
    (qp : 0<q) (qm : q≤m) (ta : t+q<a) (sa : s+q<a) (area : s*t=m*a+q)
    (cap : m≤q*d) (wide : 2≤K) (order : h+1≤K)
    (budget : m≤q*((K-1)*(h+1)+1)) (n : ℕ) :
    RealPacks A B U V n ↔ n≤((K*a+t)*b)*(((h+1)*a+s)*b)/(a*b) := by
  rw [normalize_factor gp gu gv,width,height,short,long]
  exact folded side qp qm ta sa area cap wide order budget n

theorem example4091 (n : ℕ) : RealPacks 1591 1548 14 43 n ↔ n≤4091 :=
  folded (K:=2) (t:=9) (s:=8) (q:=2) (a:=14) (b:=43) (d:=3) (m:=5) (h:=1)
    rfl (by decide) (by decide) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) n

#print axioms folded
#print axioms original_folded
#print axioms example4091
end PalletLoading.Staggered
