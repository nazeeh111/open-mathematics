import BarBound

/-! Near the area bound, every missing cell has a representative
whose two endpoints belong to [-K,K] for each tile modulus. The wall
itself has a representative there whenever its modular test passes. -/

namespace PalletLoading.Waste
open Lines Finset

variable {W H a b n m K : ℕ} {Z : Fin n → Box}

def Near (K m x : ℕ) : Prop :=
  ∃ i t : ℤ, -(K:ℤ)≤i ∧ i≤K ∧ (x:ℤ)=i+t*m

def Neighbor (K m x : ℕ) : Prop :=
  ∃ i t : ℤ, -(K:ℤ)≤i ∧ i<K ∧ (x:ℤ)=i+t*m

theorem Neighbor.left {x : ℕ} (h : Neighbor K m x) : Near K m x := by
  obtain ⟨i,t,lo,hi,e⟩ := h
  exact ⟨i,t,lo,hi.le,e⟩

private theorem after {x : ℕ} (h : x%m<K) : Neighbor K m x := by
  refine ⟨x%m,x/m,by omega,by omega,?_⟩
  have e : x=x%m+x/m*m := by rw [mul_comm (x/m),add_comm,Nat.div_add_mod]
  exact_mod_cast e

private theorem before {x : ℕ} (hm : 0<m) (h : m≤x%m+K) : Neighbor K m x := by
  refine ⟨((x%m:ℕ):ℤ)-m,((x/m:ℕ):ℤ)+1,by omega,?_,?_⟩
  · have u := Nat.mod_lt x hm
    omega
  · have e : x=x%m+x/m*m := by rw [mul_comm (x/m),add_comm,Nat.div_add_mod]
    have hz : (x:ℤ)=(x%m:ℕ)+(x/m:ℕ)*(m:ℤ) := by exact_mod_cast e
    rw [add_mul,one_mul]
    omega

private theorem congruence (hm : 0<m) (hk : K<m) (dvd : m∣a*b)
    (area : W*H=n*(a*b)+K) :
    (W%m*(H%m))%m=K ∧ ((m-W%m)*(m-H%m))%m=K := by
  have h : (W%m*(H%m))%m=K := by
    rw [← Nat.mul_mod,area,Nat.add_mod,Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right dvd n),zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hk]
  refine ⟨h,?_⟩
  have u := Nat.add_sub_of_le (Nat.mod_lt W hm).le
  have v := Nat.add_sub_of_le (Nat.mod_lt H hm).le
  have balance : (m-W%m)*(m-H%m)+m*(W%m+H%m) = W%m*(H%m)+m*m := by
    calc
      _ = (m-W%m)*(m-H%m)+(H%m+(m-H%m))*(W%m)+(W%m+(m-W%m))*(H%m) := by
        rw [u,v]; ring
      _ = W%m*(H%m)+(W%m+(m-W%m))*(H%m+(m-H%m)) := by ring
      _ = _ := by rw [u,v]
  have g := congrArg (fun x => x%m) balance
  dsimp only at g
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
  exact g.trans h

private theorem close {x y : ℕ} (hk : 0<K) (h : x*y=K) : x≤K ∧ y≤K := by
  have u : 0<x := by by_contra! e; rw [show x=0 by omega,zero_mul] at h; omega
  have v : 0<y := by by_contra! e; rw [show y=0 by omega,mul_zero] at h; omega
  exact ⟨(Nat.le_mul_of_pos_right x v).trans h.le,(Nat.le_mul_of_pos_left y u).trans h.le⟩

theorem near_wall (hm : 0<m) (hk : 0<K) (dvd : m∣a*b)
    (area : W*H=n*(a*b)+K) (test : bar W H m≤K) : Near K m W ∧ Near K m H := by
  have basic (x : ℕ) (h : x%m≤K) : Near K m x := by
    refine ⟨x%m,x/m,by omega,by omega,?_⟩
    have e : x=x%m+x/m*m := by rw [mul_comm (x/m),add_comm,Nat.div_add_mod]
    exact_mod_cast e
  rcases le_or_gt m K with small|large
  · exact ⟨basic W ((Nat.mod_lt W hm).le.trans small),
      basic H ((Nat.mod_lt H hm).le.trans small)⟩
  obtain ⟨hi,lo⟩ := congruence hm large dvd area
  rcases le_or_gt (W%m*(H%m)) K with upper|low
  · have h := close hk ((Nat.mod_eq_of_lt (upper.trans_lt large)).symm.trans hi)
    exact ⟨basic W h.1,basic H h.2⟩
  · unfold bar at test
    have lower : (m-W%m)*(m-H%m)≤K := by omega
    have h := close hk ((Nat.mod_eq_of_lt (lower.trans_lt large)).symm.trans lo)
    exact ⟨(before hm (by omega : m≤W%m+K)).left,(before hm (by omega : m≤H%m+K)).left⟩

theorem near_missing (ok : Good Z W H a b) (hm : 0<m) (hk : 0<K) (side : m=a ∨ m=b)
    (area : W*H=n*(a*b)+K) (z : ℕ×ℕ) (hz : z ∈ missing Z W H) :
    Neighbor K m z.1 ∧ Neighbor K m z.2 := by
  rcases le_or_gt m K with small|large
  · exact ⟨after ((Nat.mod_lt _ hm).trans_le small),after ((Nat.mod_lt _ hm).trans_le small)⟩
  have dvd : m∣a*b := by
    rcases side with rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  obtain ⟨hi,lo⟩ := congruence hm large dvd area
  have aux : (shadow m (missing Z W H)).card ≤ K := card_image_le.trans (ok.waste area).le
  have pos : (z.1%m,z.2%m) ∈ shadow m (missing Z W H) := mem_image.mpr ⟨z,hz,rfl⟩
  rcases ok.blocks side hm with up|down
  · have size := (card_le_card up).trans aux
    rw [upperBlock,card_product,axis_card,axis_card] at size
    have exactSize := (Nat.mod_eq_of_lt (size.trans_lt large)).symm.trans hi
    have eq : upperBlock W H m = shadow m (missing Z W H) := by
      apply eq_of_subset_of_card_le up
      rw [upperBlock,card_product,axis_card,axis_card,exactSize]
      exact aux
    have small := close hk exactSize
    rw [← eq,upperBlock,mem_product,axis_mem,axis_mem] at pos
    exact ⟨after (by omega),after (by omega)⟩
  · have size := (card_le_card down).trans aux
    rw [lowerBlock,card_product,axis_card,axis_card] at size
    have exactSize := (Nat.mod_eq_of_lt (size.trans_lt large)).symm.trans lo
    have eq : lowerBlock W H m = shadow m (missing Z W H) := by
      apply eq_of_subset_of_card_le down
      rw [lowerBlock,card_product,axis_card,axis_card,exactSize]
      exact aux
    have small := close hk exactSize
    rw [← eq,lowerBlock,mem_product,axis_mem,axis_mem] at pos
    exact ⟨before hm (by omega),before hm (by omega)⟩

/-- Signed wall residues, with their highly constrained product when
the modulus is large compared with the waste. -/
def Mark (K m X : ℕ) (i : ℤ) : Prop :=
  -(K:ℤ)≤i ∧ i≤K ∧ ∃ t : ℤ, (X:ℤ)=i+t*m

theorem labels (hm : 0<m) (hk : 0<K) (dvd : m∣a*b)
    (area : W*H=n*(a*b)+K) (test : bar W H m≤K) :
    ∃ i j : ℤ, Mark K m W i ∧ Mark K m H j ∧ (m≤2*K ∨ i*j=(K:ℤ)) := by
  rcases le_or_gt m (2*K) with small|large
  · obtain ⟨⟨i,t,lo,hi,e⟩,⟨j,u,lo',hi',e'⟩⟩ := near_wall hm hk dvd area test
    exact ⟨i,j,⟨lo,hi,t,e⟩,⟨lo',hi',u,e'⟩,Or.inl small⟩
  have base (X : ℕ) : (X:ℤ)=(X%m:ℕ)+(X/m:ℕ)*(m:ℤ) := by
    exact_mod_cast (show X=X%m+X/m*m by rw [mul_comm (X/m),add_comm,Nat.div_add_mod])
  have low (X : ℕ) (size : m-X%m≤K) : Mark K m X (-((m-X%m:ℕ):ℤ)) := by
    refine ⟨by omega,by omega,((X/m:ℕ):ℤ)+1,?_⟩
    have g := base X
    have f := Nat.mod_lt X hm
    rw [add_mul,one_mul]
    omega
  have bound : K<m := by omega
  obtain ⟨hi,lo⟩ := congruence hm bound dvd area
  rcases le_or_gt (W%m*(H%m)) K with upper|low'
  · have e := (Nat.mod_eq_of_lt (upper.trans_lt bound)).symm.trans hi
    have t := close hk e
    exact ⟨W%m,H%m,⟨by omega,by omega,W/m,base W⟩,⟨by omega,by omega,H/m,base H⟩,
      Or.inr (by exact_mod_cast e)⟩
  · unfold bar at test
    have lower : (m-W%m)*(m-H%m)≤K := by omega
    have e := (Nat.mod_eq_of_lt (lower.trans_lt bound)).symm.trans lo
    have t := close hk e
    exact ⟨_,_,low W t.1,low H t.2,Or.inr (by rw [neg_mul_neg]; exact_mod_cast e)⟩

#print axioms labels
#print axioms near_wall
#print axioms near_missing
end PalletLoading.Waste
