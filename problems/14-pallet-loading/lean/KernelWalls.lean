import KernelMap

/-! Compute the transformed walls, prove positivity and recover the
integral count at exactly the same waste. The formulas apply before
we know whether the original request is feasible. -/

namespace PalletLoading.Waste
open Lines

variable {W H a b L M c d n K : ℕ} {i j u v A B C D : ℤ}

private theorem positive_image (p : Link K a b c d A B C D)
    (big : 2*K<b) (large : 2*K<d) {t : ℤ}
    (lo : -(K:ℤ)≤i) (hi : i≤K) (low : -(K:ℤ)≤j) (high : j≤K)
    (e : (W:ℤ)=pair a b A i j t) :
    (pair c d C i j t=(W:ℤ) ∨ (K:ℤ)<pair c d C i j t) := by
  let x := (i-j)*A+t*a
  let y := (i-j)*C+t*c
  have old : (W:ℤ)=j+b*x := e
  have small : pair c d C i j t=j+d*y := rfl
  have same : 0≤x ↔ 0≤y := p.first (i-j) t (by omega) (by omega)
  have other := p.first (-(i-j)) (-t) (by omega) (by omega)
  rw [neg_mul,neg_mul,neg_mul,neg_mul] at other
  have rev : x≤0 ↔ y≤0 := by unfold x y; omega
  have xp : 0≤x := by
    by_contra bad
    have l := mul_le_mul_of_nonneg_left (show x≤ -1 by omega) (show 0≤(b:ℤ) by omega)
    rw [mul_neg_one] at l
    omega
  have yp := same.mp xp
  rcases eq_or_lt_of_le xp with z|pos
  · have yz : y=0 := le_antisymm (rev.mp z.symm.le) yp
    left
    rw [small,yz,mul_zero,old,← z,mul_zero]
  · have strong := mul_le_mul_of_nonneg_left (show 1≤y by omega) (show 0≤(d:ℤ) by omega)
    rw [mul_one] at strong
    omega

private theorem image (p : Link K a b c d A B C D) (big : 2*K<b) (large : 2*K<d)
    (f : Mark K a W i) (g : Mark K b W j) :
    ∃ L, Moves K a b c d A C W L ∧ (L=W ∨ K<L) ∧ Mark K c L i ∧ Mark K d L j := by
  obtain ⟨lo,hi,x,e⟩ := f
  obtain ⟨low,high,y,r⟩ := g
  let t := x*A-y*B
  have z : (W:ℤ)=pair a b A i j t := by
    have diff : i-j=y*b-x*a := by omega
    have eq : (i-j)*A+t*a=y := by
      rw [diff]
      unfold t
      have f := congrArg (fun m => y*m) p.det
      dsimp only at f
      linarith only [f]
    unfold pair
    rw [eq,mul_comm (b:ℤ)]
    exact r
  have bound := positive_image p big large lo hi low high z
  let L := (pair c d C i j t).toNat
  have new : (L:ℤ)=pair c d C i j t := Int.toNat_of_nonneg (by omega)
  refine ⟨L,⟨i,j,t,lo,hi,low,high,z,new⟩,by omega,⟨lo,hi,(i-j)*D+t*d,?_⟩,
    ⟨low,high,(i-j)*C+t*c,?_⟩⟩
  · rw [new,pair_other p.target,mul_comm (c:ℤ)]
  · rw [new,pair,mul_comm (d:ℤ)]

private theorem multiple {m : ℕ} {x y : ℤ}
    (w : Mark K m W x) (h : Mark K m H y) :
    ∃ z : ℤ, (W:ℤ)*H-x*y=m*z := by
  obtain ⟨_,_,s,e⟩ := w
  obtain ⟨_,_,t,f⟩ := h
  exact ⟨s*y+t*x+s*t*m,by rw [e,f]; ring⟩

private theorem transferred {x y : ℤ}
    (div : a∣W*H-K) (wa : Mark K a W x) (ha : Mark K a H y)
    (wc : Mark K c L x) (hc : Mark K c M y)
    (size : K≤W*H) (same : a=c ∨ x*y=K) :
    ∃ z : ℤ, (L:ℤ)*M-K=c*z := by
  obtain ⟨r,e⟩ := multiple wc hc
  rcases same with rfl|prod
  · obtain ⟨s,f⟩ := multiple wa ha
    obtain ⟨t,g⟩ := div
    have old : (W:ℤ)*H-K=a*(t:ℤ) := by
      have q := congrArg (fun x : ℕ => (x:ℤ)) g
      dsimp only at q
      rw [Int.natCast_sub size,Int.natCast_mul,Int.natCast_mul] at q
      exact q
    refine ⟨r-s+t,?_⟩
    linarith only [e,f,old]
  · exact ⟨r,by rw [← prod,e]⟩

private theorem count (p : Link K a b c d A B C D)
    (pos : K<L*M) (i : ∃ x : ℤ, (L:ℤ)*M-K=c*x)
    (j : ∃ y : ℤ, (L:ℤ)*M-K=d*y) :
    ∃ t : ℕ, 0<t ∧ L*M=t*(c*d)+K := by
  obtain ⟨x,hx⟩ := i
  obtain ⟨y,hy⟩ := j
  let t := C*x-D*y
  have e : (L:ℤ)*M-K=t*(c*d) := by
    calc
      _ = ((L:ℤ)*M-K)*(C*d-D*c) := by rw [p.target,mul_one]
      _ = C*d*(c*x)-D*c*(d*y) := by rw [← hx,← hy]; ring
      _ = _ := by unfold t; ring
  have u : (K:ℤ)<L*(M:ℤ) := by exact_mod_cast pos
  have tpos : 0<t := pos_of_mul_pos_left (e ▸ sub_pos.mpr u)
    (mul_nonneg (by omega : (0:ℤ)≤c) (by omega : (0:ℤ)≤d))
  refine ⟨t.toNat,by omega,?_⟩
  apply (Nat.cast_inj (R:=ℤ)).mp
  push_cast
  rw [Int.toNat_of_nonneg tpos.le]
  omega

/-- Compute the widths and count under the chosen change. If the
first modulus is short, it must remain unchanged. -/
theorem Link.walls (p : Link K a b c d A B C D)
    (big : 2*K<b) (large : 2*K<d) (keep : c=a ∨ 2*K<a)
    (hk : 0<K) (hn : 0<n) (area : W*H=n*(a*b)+K)
    (first : bar W H a≤K) (second : bar W H b≤K) :
    ∃ L M t, 0<L ∧ 0<M ∧ 0<t ∧ Moves K a b c d A C W L ∧
      Moves K a b c d A C H M ∧ L*M=t*(c*d)+K := by
  obtain ⟨i,u,wi,hu,pa⟩ := labels p.ha hk (dvd_mul_right a b) area first
  obtain ⟨j,v,wj,hv,pb⟩ := labels p.hb hk (dvd_mul_left b a) area second
  obtain ⟨L,x,l,li,lj⟩ := image p big large wi wj
  obtain ⟨M,y,m,mu,mv⟩ := image p big large hu hv
  have old : K<W*H := by
    have := Nat.mul_pos hn (Nat.mul_pos p.ha p.hb)
    omega
  have wp : 0<W := by by_contra! z; rw [show W=0 by omega,zero_mul] at old; omega
  have hp : 0<H := by by_contra! z; rw [show H=0 by omega,mul_zero] at old; omega
  have lp : 0<L := by omega
  have mp : 0<M := by omega
  have pos : K<L*M := by
    have a₁ := Nat.le_mul_of_pos_right L mp
    have a₂ := Nat.le_mul_of_pos_left M lp
    rcases l with e|e
    · rcases m with f|f
      · rwa [e,f]
      · omega
    · omega
  have div : a*b∣W*H-K := by rw [area,Nat.add_sub_cancel]; exact dvd_mul_left _ _
  have ma := transferred (dvd_trans (dvd_mul_right _ _) div) wi hu li mu old.le
    (by
      rcases pa with g|g
      · left; omega
      · exact Or.inr g)
  have mb := transferred (dvd_trans (dvd_mul_left _ _) div) wj hv lj mv old.le
    (Or.inr (pb.resolve_left (not_le.mpr big)))
  obtain ⟨t,ht,e⟩ := count p pos ma mb
  exact ⟨L,M,t,lp,mp,ht,x,y,e⟩

#print axioms Link.walls
end PalletLoading.Waste
