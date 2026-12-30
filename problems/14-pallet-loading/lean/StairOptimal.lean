import StairTight

/-! A separation at each optimal record count. The quantifier on
the input length excludes any finite list of exceptions. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs AxisChange Progression Fifteen

private theorem binary_size {n x : ℕ} (h : x<2^n) (pos : 0<x) : digits x≤n :=
  (Nat.log2_lt pos.ne').mpr h

theorem exact_separation (z C u threshold : ℕ) (hz : z≤1) :
    ∃ W H a b k l M G : ℕ,
      let N := inputSize W H a b k l
      0<a ∧ a<b ∧ b≤W ∧ b≤H ∧ 0<k ∧ 0<l ∧ threshold<N ∧
      OptimalCode W H a b k l M (4+z) ∧
      C*N^u<G ∧ G≤k ∧ G<M ∧ Minimum W H a b k l M ∧
      (∀ K, RealSplit W H a b K l ↔ K≤k) ∧
      (∀ K, Guillotine W H a b K l ↔ K+G≤k) ∧
      (∀ t, RealPacks W H a b t ↔ t≤k+l+1) := by
  obtain ⟨n,low,gain⟩ := exponential (C*2^u) u threshold
  obtain ⟨W,H,a,b,k,l,M,⟨ha,ab,x,y,w,h,hk,hl,c⟩,records,high,grids,f,g,total⟩ :=
    sharp_sizes n z hz
  have hb := ha.trans ab
  have pos : 0<k := (show 0<(2:ℕ)^n by positivity).trans_le hk
  have size : n<digits k := by
    unfold digits
    apply lt_of_not_ge
    intro bad
    have small := (Nat.log2_lt pos.ne').mp (show k.log2<n by omega)
    omega
  have d₁ := binary_size w (hb.trans_le x)
  have d₂ := binary_size h (hb.trans_le y)
  have d₃ := binary_size ((ab.trans_le x).trans w) ha
  have d₄ := binary_size (x.trans_lt w) hb
  have d₅ := binary_size (show k<2^(4*n+7) by omega) pos
  have d₆ := binary_size (show l<2^(4*n+7) by omega) hl
  let N := inputSize W H a b k l
  have upper : N≤2*(6*(4*n+6)) := by unfold N inputSize; omega
  have below : threshold<N := by unfold N inputSize; omega
  have extra : C*N^u<2^n := by
    rw [mul_assoc C,← mul_pow] at gain
    exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left upper u)).trans_lt gain
  exact ⟨W,H,a,b,k,l,M,2^n,ha,ab,x,y,pos,hl,below,records,extra,hk,high,grids,f,g,total⟩

#print axioms exact_separation
end PalletLoading.Support.Sampling.Profile.Runs
