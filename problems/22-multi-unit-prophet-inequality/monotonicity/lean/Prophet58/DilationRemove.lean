import Prophet58.DilationCount
import Prophet58.MarginWindow

/-! Exact deletion from the previously verified finite set.
In the new table the first coordinate is k. In the old set it is M. -/
namespace Prophet58.Dilation
open Finset
attribute [local irreducible] cut Margin.pairs budget
set_option maxHeartbeats 1400000

def exchange : (Σ _k : ℕ, ℕ) ↪ (Σ _m : ℕ, ℕ) where
  toFun p := ⟨p.2,p.1⟩
  inj' := by
    rintro ⟨k,m⟩ ⟨i,j⟩ eq
    have p : m = j := congrArg Sigma.fst eq
    have q : k = i := congrArg (fun x : Σ _m : ℕ, ℕ => x.2) eq
    rw [p,q]

def window := Margin.pairs \ cut.map exchange

variable {k m : ℕ}

theorem upper_iff (p : 5 ≤ k) : m ≤ upperM k ↔ m < 125000 ∧ k*m < 2500*(k+m) := by
  unfold upperM
  split
  next h =>
    have e := Nat.mul_le_mul_right m h
    constructor
    · intro a
      refine ⟨by omega,?_⟩
      nlinarith only [e,p]
    exact fun a => by omega
  next h =>
    rw [le_min_iff,Nat.le_div_iff_mul_le (by omega : 0 < k-2500),
      Nat.mul_sub,mul_comm m k,show m*2500=2500*m by omega]
    omega

theorem mem_cut :
    (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ cut.map exchange ↔
      5 ≤ k ∧ k ≤ 2616 ∧ budget k ≤ m ∧ m < 125000 ∧ k*m < 2500*(k+m) := by
  change exchange (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ cut.map exchange ↔ _
  rw [mem_map',cut,mem_sigma,mem_range]
  simp only [show (2:ℕ)^12=4096 by decide]
  split
  next g =>
    rw [mem_Icc,upper_iff g.1]
    omega
  next g =>
    constructor
    · rintro ⟨_,h⟩
      simp at h
    · intro h
      omega

theorem cut_subset (w : Covered 5 2616 budget) : cut.map exchange ⊆ Margin.pairs := by
  rintro ⟨m,k⟩ h
  obtain ⟨p,q,t,u,d⟩ := mem_cut.mp h
  have c := (w k p q).1.trans t
  have hm : 13 ≤ m := by omega
  exact Margin.mem_pairs.mpr ⟨hm,u,p,(Margin.last_iff hm).mpr ⟨by omega,.inl (by omega),d⟩⟩

theorem mem_window :
    (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ window ↔
      Margin.rangeTest k m ∧ (2616 < k ∨ m < budget k) := by
  rw [window,mem_sdiff,Margin.mem_pairs,mem_cut]
  constructor
  · rintro ⟨h,f⟩
    obtain ⟨a,b,c,d⟩ := h
    have t := ((Margin.last_iff a).mp d).2.2
    exact ⟨⟨a,b,c,d⟩,by omega⟩
  · rintro ⟨h,l⟩
    refine ⟨h,?_⟩
    rintro ⟨_,q,p,_,_⟩
    omega

theorem count (w : Covered 5 2616 budget) : window.card = 145319847 := by
  rw [window,card_sdiff (cut_subset w),card_map,Margin.number_of_pairs,card_cut]

end Prophet58.Dilation
