import KernelAccelerate
import KernelPlan

/-! A deterministic choice of the plan. The signed wall residues
are read off by a remainder and one comparison. Only the two board
coordinates need to be changed on the decision path. -/

namespace PalletLoading.Waste
open Lines

variable {P : Board} {a b K W L m : ℕ} {A B C D : ℤ} {t : Target}

def center (K m W : ℕ) : ℤ :=
  if W%m≤K then (W%m:ℕ) else ((W%m:ℕ):ℤ)-m

theorem center_mark (h : Near K m W) : Mark K m W (center K m W) := by
  obtain ⟨i,t,lo,hi,e⟩ := h
  have nat : (W:ℤ)=(W%m:ℕ)+(W/m:ℕ)*(m:ℤ) := by
    exact_mod_cast (show W=W%m+W/m*m by rw [mul_comm (W/m),add_comm,Nat.div_add_mod])
  unfold center
  split
  · exact ⟨by omega,by omega,W/m,nat⟩
  · rename_i beyond
    have low : (W/m:ℕ)<t := by
      by_contra small
      have ord := mul_le_mul_of_nonneg_right (le_of_not_gt small) (show 0≤(m:ℤ) by omega)
      omega
    have ord := mul_le_mul_of_nonneg_right (show (W/m:ℕ)+(1:ℤ)≤t by omega)
      (show 0≤(m:ℤ) by omega)
    rw [add_mul,one_mul] at ord
    refine ⟨by omega,?_,((W/m:ℕ):ℤ)+1,by rw [add_mul,one_mul]; omega⟩
    by_cases z : m=0
    · subst m
      simp only [Nat.mod_zero,Nat.cast_zero,mul_zero,add_zero] at *
      omega
    · have u := Nat.mod_lt W (Nat.pos_of_ne_zero z)
      omega

def Axis.choose (K a b W : ℕ) : Axis := ⟨center K a W,center K b W⟩

private theorem nonnegative (p : Link K a b t.c t.d A B t.C t.D)
    (big : 2*K<b) (large : 2*K<t.d) {i j s : ℤ}
    (lo : -(K:ℤ)≤i) (hi : i≤K) (low : -(K:ℤ)≤j) (high : j≤K)
    (e : (W:ℤ)=pair a b A i j s) : 0≤pair t.c t.d t.C i j s := by
  let x := (i-j)*A+s*a
  let y := (i-j)*t.C+s*t.c
  have old : (W:ℤ)=j+b*x := e
  have same : 0≤x ↔ 0≤y := p.first (i-j) s (by omega) (by omega)
  have other := p.first (-(i-j)) (-s) (by omega) (by omega)
  rw [neg_mul,neg_mul,neg_mul,neg_mul] at other
  have rev : x≤0 ↔ y≤0 := by unfold x y; omega
  have xp : 0≤x := by
    by_contra bad
    have l := mul_le_mul_of_nonneg_left (show x≤ -1 by omega) (show 0≤(b:ℤ) by omega)
    rw [mul_neg_one] at l
    omega
  have yp := same.mp xp
  change 0≤j+t.d*y
  rcases eq_or_lt_of_le xp with z|pos
  · have yz : y=0 := le_antisymm (rev.mp z.symm.le) yp
    rw [← z,mul_zero] at old
    rw [yz,mul_zero]
    omega
  · have strong := mul_le_mul_of_nonneg_left (show 1≤y by omega) (show 0≤(t.d:ℤ) by omega)
    rw [mul_one] at strong
    omega

private theorem chosen (p : Link K a b t.c t.d (inv a b) B t.C t.D)
    (big : 2*K<b) (large : 2*K<t.d)
    (h : Moves K a b t.c t.d (inv a b) t.C W L) :
    let x := Axis.choose K a b W
    x.Valid a b W K t ∧ (x.image a b W t).toNat=L := by
  have hw : Near K a W ∧ Near K b W := by
    obtain ⟨i,j,r,lo,hi,low,high,e,_⟩ := h
    refine ⟨⟨i,(i-j)*B+r*b,lo,hi,?_⟩,⟨j,(i-j)*inv a b+r*a,low,high,?_⟩⟩
    · rw [e,pair_other p.det,mul_comm (a:ℤ)]
    · rw [e,pair,mul_comm (b:ℤ)]
  let x := Axis.choose K a b W
  have first : Mark K a W x.i := center_mark hw.1
  have second : Mark K b W x.j := center_mark hw.2
  obtain ⟨lo,hi,i,ei⟩ := first
  obtain ⟨low,high,j,ej⟩ := second
  let s := i*inv a b-j*B
  have e : (W:ℤ)=pair a b (inv a b) x.i x.j s := by
    have diff : x.i-x.j=j*b-i*a := by omega
    have f : (x.i-x.j)*inv a b+s*a=j := by
      rw [diff]
      unfold s
      have g := congrArg (fun z => j*z) p.det
      dsimp only at g
      linarith only [g]
    rw [pair,f,mul_comm (b:ℤ)]
    exact ej
  have index : x.index a b W=s := by
    have ha := p.ha
    have hb := p.hb
    have pos : 0<(a:ℤ)*b := mul_pos (by omega) (by omega)
    have eq : (W:ℤ)-x.j-b*((x.i-x.j)*inv a b)=s*(a*(b:ℤ)) := by
      rw [e]
      unfold pair
      ring
    unfold Axis.index
    rw [eq,Int.mul_ediv_cancel _ pos.ne']
  have valid : x.Valid a b W K t :=
    ⟨⟨lo,hi,low,high⟩,by rwa [index],by
      rw [Axis.image,index]
      exact nonnegative (t:=t) p big large lo hi low high e⟩
  obtain ⟨u,f⟩ := interpolate (by omega) (by have := p.ha; omega)
    (by have := p.hc; omega) p.first
  obtain ⟨v,g⟩ := interpolate (by omega) (by have := p.hb; omega)
    (by have := p.hd; omega) p.second
  have eq := (p.coord f g (Axis.move valid)).symm.trans (p.coord f g h)
  exact ⟨valid,by exact_mod_cast eq⟩

def Plan.choose (P : Board) (K : ℕ) : Plan :=
  if P.b≤2*K then ⟨⟨0,0,0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ else
  ⟨Gap.find K P.a P.b,Axis.choose K P.a P.b P.W,Axis.choose K P.a P.b P.H⟩

theorem Plan.choose_valid (hk : 0<K) (h : P.Ok K)
    (first : bar P.W P.H P.a≤K) (second : bar P.W P.H P.b≤K) :
    (choose P K).Valid P K := by
  obtain ⟨_,_,ha,ab,cop,hn,area⟩ := h
  rw [choose]
  split
  · rename_i small
    have z : Axis.Small ⟨0,0⟩ K := by unfold Axis.Small; dsimp; omega
    exact ⟨by unfold Gap.Valid; dsimp; omega,z,z,Or.inl small⟩
  rename_i notsmall
  have big := lt_of_not_ge notsmall
  have valid := Gap.find_valid hk cop
  let gap := Gap.find K P.a P.b
  let target := gap.target K P.a P.b
  obtain ⟨link,_,lo,_,keep⟩ := Gap.link ha big cop valid
  obtain ⟨L,M,t,lp,mp,tp,width,height,total⟩ := link.walls big lo keep hk hn area first second
  obtain ⟨hx,ex⟩ := chosen (t:=target) link big lo width
  obtain ⟨hy,ey⟩ := chosen (t:=target) link big lo height
  have size : (L*M-K)/(target.c*target.d)=t := by
    rw [total,Nat.add_sub_cancel]
    exact Nat.mul_div_cancel _ (Nat.mul_pos link.hc link.hd)
  refine ⟨valid,hx.1,hy.1,Or.inr ⟨hx,hy,?_⟩⟩
  simp only [Plan.result,if_neg notsmall]
  let x := (Axis.choose K P.a P.b P.W).image P.a P.b P.W target
  let y := (Axis.choose K P.a P.b P.H).image P.a P.b P.H target
  change x.toNat=L at ex
  change y.toNat=M at ey
  change 0<x.toNat ∧ 0<y.toNat ∧ 0<(x.toNat*y.toNat-K)/(target.c*target.d) ∧
    x.toNat*y.toNat=(x.toNat*y.toNat-K)/(target.c*target.d)*(target.c*target.d)+K
  rw [ex,ey,size]
  exact ⟨lp,mp,tp,total⟩

#print axioms center_mark
#print axioms Plan.choose_valid
end PalletLoading.Waste
