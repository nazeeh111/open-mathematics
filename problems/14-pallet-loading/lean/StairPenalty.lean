import StairDifference
import StairCertified

/-! An exponential loss under full cuts, at one prescribed vertical
count and one tile below the unrestricted optimum. Each such split
also has exact grid minimum 3d+2. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Fifteen Progression AxisChange

variable {d g m : ℕ}

private theorem estimate (h : 0<m) (x : d=2*m+1) (y : g=m+1) :
    let a := short d g
    let b := long d g
    let W := width d g
    let H := board d g
    let N := (d+2)*(d-1)*g+g
    let L := 64*m^4
    0<a ∧ a<b ∧ b≤W ∧ b≤H ∧ W<L ∧ H<L ∧ N<L := by
  have s : short d g=2*m*g+1 := by unfold short; rw [x,add_tsub_cancel_right]
  have t : long d g=d*g+1 := rfl
  have d₁ : d≤3*m := by omega
  have d₂ : d+2≤5*m := by omega
  have g₁ : g≤2*m := by omega
  have m₁ : m≤m^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ h
  have m₂ : m^2≤m^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h
  have m₃ : m^3≤m^4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h
  have z : d*g≤6*m^2 := by linarith only [Nat.mul_le_mul d₁ g₁]
  have pos : 0<g := by omega
  have dx : d*g=2*m*g+g := by rw [x]; ring
  have low : 2≤short d g := by
    have := Nat.mul_pos h pos
    linarith only [this,s]
  have b : long d g≤7*m^2 := by omega
  have a : short d g<long d g := by omega
  have bound : width d g≤42*m^4 := by
    unfold width
    linarith only [Nat.mul_le_mul z (a.le.trans b)]
  have high : board d g≤28*m^3 := by
    unfold board
    linarith only [Nat.mul_le_mul d₁ b,a,b,m₂]
  have cost : (d+2)*(d-1)*g+g≤32*m^3 := by
    have half := Nat.mul_le_mul d₂ ((Nat.sub_le d 1).trans d₁)
    linarith only [Nat.mul_le_mul half g₁,g₁,m₁,m₂]
  have wide : long d g≤width d g := by
    have e := Nat.mul_le_mul_left (d*g) low
    have := Nat.mul_pos (show 0<d by omega) pos
    unfold width
    omega
  have tall : long d g≤board d g :=
    (Nat.le_mul_of_pos_left _ (show 0<d by omega)).trans (Nat.le_add_right _ _)
  dsimp only
  omega

theorem penalty (m : ℕ) (pos : 0<m) :
    let d := 2*m+1
    let g := m+1
    let W := width d g
    let H := board d g
    let a := short d g
    let b := long d g
    let k := horizontal d g m m
    let l := vertical d m m
    (∀ K, Sampled d g K l ↔ K≤k) ∧
    (∀ K, RealSplit W H a b K l ↔ K≤k) ∧
    (∀ K, Guillotine W H a b K l ↔ K+m≤k) ∧
    Minimum W H a b k l (3*d+2) ∧
    (∀ n, RealPacks W H a b n ↔ n≤k+l+1) := by
  let d := 2*m+1
  let g := m+1
  have hd : 3≤d := by unfold d; omega
  have p : Parameters d g m m :=
    ⟨⟨hd,Nat.succ_pos _⟩,pos,by unfold d; omega,Nat.lt_succ_self _⟩
  have a : Quota d g m m 0 :=
    ⟨p.toScale,p.room.le,by unfold d; omega,p.toScale.hd,fun h => False.elim (p.room.ne h)⟩
  have sample : sampleFee d m 0=0 := by simp [sampleFee]
  have cost : fee d m m 0=0 := by simp [fee,bit]
  have extra : cutFee d m 0=m := by unfold cutFee bit d; simp; omega
  refine ⟨?_,?_,?_,p.minimum le_rfl,?_⟩
  · intro K
    have t := a.charge (k:=K)
    change Sampled d g K (vertical d m m) ↔ K+0+sampleFee d m 0≤horizontal d g m m at t
    rwa [sample,add_zero] at t
  · intro K
    simpa only [add_zero,cost] using a.real (k:=K)
  · intro K
    simpa only [add_zero,extra] using a.guillotine (k:=K)
  · intro n
    simpa only [show g-m=1 by unfold g; omega] using p.optimum n

/-- Each integer input has at most 4n+6 bits, and exactly 2^n
horizontal tiles are lost under a guillotine requirement. -/
theorem binary_penalty (n : ℕ) :
    let L := 2^(4*n+6)
    ∃ W H a b k l M : ℕ,
      (0<a ∧ a<b ∧ b≤W ∧ b≤H ∧ W<L ∧ H<L ∧ k+l+1<L) ∧
      2^n<M ∧ Minimum W H a b k l M ∧
      (∀ K, RealSplit W H a b K l ↔ K≤k) ∧
      (∀ K, Guillotine W H a b K l ↔ K+2^n≤k) ∧
      (∀ t, RealPacks W H a b t ↔ t≤k+l+1) := by
  let m := 2^n
  let d := 2*m+1
  let g := m+1
  have pos : 0<m := by unfold m; positivity
  have p : Parameters d g m m :=
    ⟨⟨by unfold d; omega,Nat.succ_pos _⟩,pos,by unfold d; omega,Nat.lt_succ_self _⟩
  obtain ⟨_,f,u,minimum,opt⟩ := penalty m pos
  have total := p.gap
  rw [show g-m=1 by unfold g; omega] at total
  have size : (2:ℕ)^(4*n+6)=64*m^4 := by
    rw [show 4*n+6=6+n*4 by omega,pow_add,pow_mul]
    rfl
  refine ⟨width d g,board d g,short d g,long d g,
    horizontal d g m m,vertical d m m,3*d+2,?_,?_,minimum,f,u,opt⟩
  · dsimp only
    rw [size,total]
    exact estimate pos rfl rfl
  · change m<3*d+2
    unfold d
    omega

#print axioms penalty
#print axioms binary_penalty
end PalletLoading.Support.Sampling.Profile.Stairs
