import StairClassification

/-! Either optimal record count can occur together with an
exponential grid requirement and an exponential guillotine loss.
Both kinds of instances are one tile short of the optimum. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Finset Stairs Progression Fifteen

def OptimalCode (W H a b k l M z : ℕ) : Prop :=
  (∃ R : Fin z → Run, (∑ i, (R i).bits)≤z*(8*inputSize W H a b k l+15) ∧
    check W H a b k l R=true ∧ (∑ i, (R i).times)=M) ∧
  ∀ m (R : Fin m → Run), check W H a b k l R=true → z≤m

theorem Fewest.code {d g q e z : ℕ} (x : Fewest d g q e z) :
    OptimalCode (width d g) (board d g) (short d g) (long d g)
      (horizontal d g q e) (vertical d q e) (3*d+2) z := by
  obtain ⟨⟨R,h,ok,n⟩,best⟩ := x
  refine ⟨⟨R,?_,ok,n⟩,best⟩
  let N := inputSize (width d g) (board d g) (short d g) (long d g)
    (horizontal d g q e) (vertical d q e)
  have single (i : Fin z) : (R i).bits≤8*N+15 := by
    have := Run.bits_bound (h i)
    unfold N inputSize
    omega
  have y : (∑ i, (R i).bits)≤∑ _i : Fin z, (8*N+15) := sum_le_sum (fun i _ => single i)
  rwa [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at y

theorem sharp_sizes (n z : ℕ) (hz : z≤1) :
    let L := 2^(4*n+7)
    ∃ W H a b k l M : ℕ,
      (0<a ∧ a<b ∧ b≤W ∧ b≤H ∧ W<L ∧ H<L ∧ 2^n≤k ∧ 0<l ∧ k+l+1<L) ∧
      OptimalCode W H a b k l M (4+z) ∧
      2^n<M ∧ Minimum W H a b k l M ∧
      (∀ K, RealSplit W H a b K l ↔ K≤k) ∧
      (∀ K, Guillotine W H a b K l ↔ K+2^n≤k) ∧
      (∀ t, RealPacks W H a b t ↔ t≤k+l+1) := by
  let m := 2^n
  let d := 2*m+1
  let q := m+z
  let g := q+1
  have pos : 0<m := by unfold m; positivity
  have hd : 3≤d := by unfold d; omega
  have fit : m≤q := Nat.le_add_right _ _
  have p : Parameters d g q m :=
    ⟨⟨hd,Nat.succ_pos _⟩,pos,by unfold d; omega,Nat.lt_succ_self _⟩
  have a : short d g>0 := Scale.ha _ _
  have ab : short d g<long d g := by
    have := p.toScale.shift
    have := p.positive
    omega
  have w : long d g≤width d g := by
    have w := p.toScale.triangle.long
    have slots : 0<g*(d-1) := Nat.mul_pos p.positive (by omega)
    apply le_trans _ (Nat.div_mul_le_self _ (long d g))
    rw [w]
    exact Nat.le_mul_of_pos_left _ slots
  have h : long d g≤board d g :=
    (Nat.le_mul_of_pos_left _ p.toScale.hd).trans (Nat.le_add_right _ _)
  have x : d≤3*m := by unfold d; omega
  have y : g≤3*m := by unfold g q; omega
  have product : d*g≤9*m^2 := by linarith only [Nat.mul_le_mul x y]
  have inc : m^2≤m^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ pos
  have more : m^3≤m^4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ pos
  have low : m≤m^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have upper := p.toScale.small.1.trans product
  have inside : width d g<128*m^4 := by
    unfold width
    linarith only [Nat.mul_le_mul product upper,pos,low,inc,more]
  have top : board d g<128*m^4 := by
    have b : long d g≤10*m^2 := by unfold long; omega
    unfold board
    linarith only [Nat.mul_le_mul x b,upper,inc,more,low,pos]
  have gap1 : g-q=1 := by unfold g; omega
  have size : horizontal d g q m+vertical d q m+1<128*m^4 := by
    have gap := p.gap
    rw [gap1] at gap
    have u : d+2≤5*m := by omega
    have s : (d-1)*g≤9*m^2 := (Nat.mul_le_mul_right g (Nat.sub_le d 1)).trans product
    linarith only [gap,Nat.mul_le_mul u s,y,pos,low,inc,more]
  have kh : m≤horizontal d g q m := by unfold horizontal; omega
  have lv : 0<vertical d q m := Nat.mul_pos p.toScale.hd
    (pos.trans_le (Nat.le_add_left _ _))
  have bound : (2:ℕ)^(4*n+7)=128*m^4 := by
    rw [show 4*n+7=7+n*4 by omega,pow_add,pow_mul]
    rfl
  have zsize : recordCount d q m=4+z := by
    rw [recordCount,show q-m=z by unfold q; omega,Nat.mod_eq_of_lt (by omega : z<d+1)]
    split <;> omega
  have code := (minimum_records p fit).code
  rw [zsize] at code
  have quota : Quota d g q m 0 :=
    ⟨p.toScale,p.room.le,by unfold d; omega,p.toScale.hd,fun h => False.elim (p.room.ne h)⟩
  have extra : cutFee d m 0=m := by unfold cutFee bit d; simp; omega
  dsimp only
  rw [bound]
  refine ⟨width d g,board d g,short d g,long d g,
    horizontal d g q m,vertical d q m,3*d+2,
    ⟨a,ab,w,h,inside,top,kh,lv,size⟩,code,
    ?_,p.minimum fit,?_,?_,?_⟩
  · change m<3*d+2
    unfold d
    omega
  · intro K
    have cost : fee d q m 0=0 := by simp [fee,bit,Nat.sub_eq_zero_of_le fit]
    simpa only [add_zero,cost] using quota.real (k:=K)
  · intro K
    simpa only [add_zero,extra] using quota.guillotine (k:=K)
  · intro t
    simpa only [gap1] using p.optimum t

#print axioms Fewest.code
#print axioms sharp_sizes
end PalletLoading.Support.Sampling.Profile.Runs
