import SupportRays
import SupportClip

/-! The supporting wall is attained by a fitting pair. The identity of
such a pair and the integer part of the wall divided by the modulus
survive a change of the two ratios that preserves bounded linear signs.
On the resulting region, failure is the conjunction of two strict
linear comparisons. -/

namespace PalletLoading.Support
open Finset AxisChange Lines Rays

variable {W H a b k l m z w M Z V B D X Y i j r s p q : ℕ}

/-- A convenient version of the sign condition in natural arithmetic. -/
private theorem compare (sig : Same B z w m Z V M)
    {a b c d e f : ℕ} (ha : a≤B) (hb : b≤B) (hc : c≤B)
    (hd : d≤B) (he : e≤B) (hf : f≤B) :
    (a*z+b*w+c*m ≤ d*z+e*w+f*m → a*Z+b*V+c*M ≤ d*Z+e*V+f*M) ∧
    (a*z+b*w+c*m < d*z+e*w+f*m → a*Z+b*V+c*M < d*Z+e*V+f*M) := by
  have h := sig ((d:ℤ)-a) ((e:ℤ)-b) ((f:ℤ)-c)
    (by unfold Bounded; omega) (by unfold Bounded; omega) (by unfold Bounded; omega)
  have diff (x y t : ℕ) :
      ((d:ℤ)-a)*x+((e:ℤ)-b)*y+((f:ℤ)-c)*t =
        ((d*x+e*y+f*t : ℕ):ℤ)-((a*x+b*y+c*t : ℕ):ℤ) := by
    push_cast
    ring
  rw [diff,diff] at h
  unfold Keeps at h
  omega

private theorem active (ha : 0<a) (hb : 0<b) (W m z : ℕ) :
    ∃ i j, i*a+j*b≤W ∧ wall W a b m z=j*z+i*m := by
  let S := (range (W+1) ×ˢ range (W+1)).filter (fun t : ℕ × ℕ => t.1*a+t.2*b≤W)
  have ne : S.Nonempty := ⟨(0,0),by simp [S]⟩
  obtain ⟨⟨i,j⟩,mem,e⟩ := exists_mem_eq_sup S ne (fun t => t.1*m+t.2*z)
  exact ⟨i,j,(mem_filter.mp mem).2,(wall_eq ha hb).trans (e.trans (add_comm _ _))⟩

/-- Both versions use the same supporting pair and the same quotient. -/
private theorem axis (ha : 0<a) (hb : 0<b) (hm : 0<m) (hM : 0<M)
    (sig : Same B z w m Z V M) (hz : z≤W*m) (size : W*W+W+1≤D) (big : D≤B) :
    ∃ i j p : ℕ, i≤D ∧ j≤D ∧ p+1≤D ∧
      wall W a b m z=j*z+i*m ∧ wall W a b M Z=j*Z+i*M ∧
      wall W a b m z/m=p ∧ wall W a b M Z/M=p := by
  obtain ⟨i,j,fit,e⟩ := active ha hb W m z
  have old : FitsInto W a b (wall W a b m z) m z := (wall_le_iff ha hb).mp le_rfl
  have iW : i≤W := by have := Nat.le_mul_of_pos_right i ha; omega
  have jW : j≤W := by have := Nat.le_mul_of_pos_right j hb; omega
  have iB : i≤B := by omega
  have jB : j≤B := by omega
  have new : wall W a b M Z=j*Z+i*M := by
    apply le_antisymm
    · apply (wall_le_iff ha hb).mpr
      intro u v room
      have uB : u≤B := by have := Nat.le_mul_of_pos_right u ha; omega
      have vB : v≤B := by have := Nat.le_mul_of_pos_right v hb; omega
      have h := (compare sig vB (Nat.zero_le B) uB jB (Nat.zero_le B) iB).1
      simp only [zero_mul,add_zero] at h
      rw [add_comm]
      apply h
      rw [add_comm (v*z),← e]
      exact old _ _ room
    · rw [add_comm (j*Z)]
      exact ((wall_le_iff ha hb).mp le_rfl) i j fit
  let p := (j*z+i*m)/m
  have pd : p+1≤D := by
    have a₁ : j*z+i*m ≤ (W*W+W)*m := by
      rw [add_mul,mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul jW hz) (Nat.mul_le_mul_right _ iW)
    have a₂ : (j*z+i*m)/m ≤ ((W*W+W)*m)/m := Nat.div_le_div_right a₁
    rw [Nat.mul_div_cancel _ hm] at a₂
    omega
  have pl : p*m ≤ j*z+i*m := Nat.div_mul_le_self _ _
  have ph : j*z+i*m < (p+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have low := (compare sig (Nat.zero_le B) (Nat.zero_le B) (show p≤B by omega)
    jB (Nat.zero_le B) iB).1
  have high := (compare sig jB (Nat.zero_le B) iB
    (Nat.zero_le B) (Nat.zero_le B) (show p+1≤B by omega)).2
  simp only [zero_mul,add_zero,zero_add] at low high
  have lo := (Nat.le_div_iff_mul_le hM).mpr (low pl)
  have hi := (Nat.div_lt_iff_lt_mul hM).mpr (high ph)
  exact ⟨i,j,p,by omega,by omega,pd,e,new,by rw [e],by rw [new]; omega⟩

/-- Remove the common denominator from both branches of the loss. -/
private theorem loss_iff (hm : 0<m) (px : X/m=p) (qy : Y/m=q) :
    ¬ k*(z*m)+l*(m*w)+bar X Y m ≤ X*Y ↔
    q*X+p*Y < k*z+l*w+p*q*m ∧
    (q+1)*X+(p+1)*Y < k*z+l*w+(p+1)*(q+1)*m := by
  let x := X%m
  let y := Y%m
  have hx : p*m+x=X := by rw [← px,mul_comm]; exact Nat.div_add_mod _ _
  have hy : q*m+y=Y := by rw [← qy,mul_comm]; exact Nat.div_add_mod _ _
  have gx : X+(m-x)=(p+1)*m := by
    have : x<m := Nat.mod_lt _ hm
    rw [add_mul,one_mul]
    omega
  have gy : Y+(m-y)=(q+1)*m := by
    have : y<m := Nat.mod_lt _ hm
    rw [add_mul,one_mul]
    omega
  have first : X*Y+p*q*m*m=(q*X+p*Y)*m+x*y := by
    rw [← hx,← hy]
    ring
  have last : X*Y+(p+1)*(q+1)*m*m=((q+1)*X+(p+1)*Y)*m+(m-x)*(m-y) := by
    calc
      _ = X*Y+(X+(m-x))*(Y+(m-y)) := by rw [gx,gy]; ring
      _ = (Y+(m-y))*X+(X+(m-x))*Y+(m-x)*(m-y) := by ring
      _ = _ := by rw [gx,gy]; ring
  have branch (i j c : ℕ) (eq : X*Y+i*j*m*m=(j*X+i*Y)*m+c) :
      X*Y < k*(z*m)+l*(m*w)+c ↔ j*X+i*Y < k*z+l*w+i*j*m := by
    have e : (j*X+i*Y)*m < (k*z+l*w+i*j*m)*m ↔ j*X+i*Y < k*z+l*w+i*j*m :=
      Nat.mul_lt_mul_right hm
    rw [add_mul (k*z+l*w),show (k*z+l*w)*m=k*(z*m)+l*(m*w) by ring] at e
    omega
  rw [← branch p q _ first,← branch (p+1) (q+1) _ last]
  unfold bar x y
  omega

private theorem row (sig : Same (2*(D*D)+D : ℕ) z w m Z V M)
    (hi : i≤D) (hj : j≤D) (hr : r≤D) (hs : s≤D)
    (hp : p≤D) (hq : q≤D) (hk : k≤D) (hl : l≤D)
    (old : q*(j*z+i*m)+p*(s*w+r*m) < k*z+l*w+p*q*m) :
    q*(j*Z+i*M)+p*(s*V+r*M) < k*Z+l*V+p*q*M := by
  have qj := Nat.mul_le_mul hq hj
  have qi := Nat.mul_le_mul hq hi
  have ps := Nat.mul_le_mul hp hs
  have pr := Nat.mul_le_mul hp hr
  have pq := Nat.mul_le_mul hp hq
  rw [two_mul] at sig
  have h := (compare sig (a:=q*j) (b:=p*s) (c:=q*i+p*r) (d:=k) (e:=l) (f:=p*q)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2
  have expand (z w m : ℕ) :
      q*(j*z+i*m)+p*(s*w+r*m)=q*j*z+p*s*w+(q*i+p*r)*m := by ring
  rw [expand] at old ⊢
  exact h old

/-- On a bounded pair of ratios the sign information of one polynomial
coefficient bound suffices to transfer any strict failure. -/
theorem fail_transfer (ha : 0<a) (hb : 0<b) (hm : 0<m) (hM : 0<M)
    (sig : Same (2*(D*D)+D : ℕ) z w m Z V M)
    (hz : z≤W*m) (hw : w≤H*m) (u : W*W+W+1≤D) (v : H*H+H+1≤D)
    (hk : k≤D) (hl : l≤D) (bad : ¬Pass W H a b k l m z w) :
    ¬Pass W H a b k l M Z V := by
  have swap : Same (2*(D*D)+D : ℕ) w z m V Z M := by
    intro a b c x y e
    have r := sig b a c y x e
    rw [add_comm (b*↑z),add_comm (b*↑Z)] at r
    exact r
  obtain ⟨i,j,p,hi,hj,hp,e,f,d,g⟩ := axis ha hb hm hM sig hz u (by omega)
  obtain ⟨r,s,q,hr,hs,hq,h,t,c,y⟩ := axis ha hb hm hM swap hw v (by omega)
  have old := (loss_iff hm d c).mp bad
  rw [e,h] at old
  apply (loss_iff hM g y).mpr
  rw [f,t]
  exact ⟨row sig hi hj hr hs (by omega) (by omega) hk hl old.1,
    row sig hi hj hr hs hp hq hk hl old.2⟩

#print axioms fail_transfer
end PalletLoading.Support
