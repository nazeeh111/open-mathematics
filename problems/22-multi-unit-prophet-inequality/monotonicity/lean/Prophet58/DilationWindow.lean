import Prophet58.DilationRemove
import Prophet58.DilationApply

/-! The two extremal pairs, in the original budget coordinates, and
validity of the strict comparison on the complement. -/
namespace Prophet58.Dilation
attribute [local irreducible] window Margin.pairs budget
set_option maxHeartbeats 1200000

variable {k m n : ℕ} (w : Covered 5 2616 budget)
include w

theorem outside (hk : 1 ≤ k) (ht : k ≤ n)
    (r : (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∉ window) :
    IID.ratioInf k (n+1) < IID.ratioInf k n := by
  by_contra e
  have z := Margin.restrict_domain hk ht e
  have low := z.2.2.1
  have a : ¬ (2616 < k ∨ n+1-k < budget k) := fun q => r (mem_window.mpr ⟨z,q⟩)
  exact e ((along w low (by omega) (by omega)).strict hk ht)

theorem dimensions (v : (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ window) :
    k ≤ 22495 ∧ m ≤ 55999 ∧ k+m ≤ 58615 := by
  obtain ⟨r,u⟩ := mem_window.mp v
  have b := (Margin.short_domain r).1
  have s := ((Margin.last_iff r.1).mp r.2.2.2).2.2
  refine ⟨b,?_⟩
  rcases le_or_gt k 2616 with h|h
  · have y := (w k r.2.2.1 h).2.1
    omega
  have l : k+m ≤ 58615 := by
    by_contra! a
    have d : 2617 ≤ m := by omega
    nlinarith only [s,a,h,d]
  omega

omit w in
theorem ends :
    (⟨2812,22495⟩ : Σ _m : ℕ, ℕ) ∈ window ∧
    (⟨55999,2616⟩ : Σ _m : ℕ, ℕ) ∈ window := by
  rw [mem_window,mem_window]
  unfold Margin.rangeTest budget
  decide +kernel

theorem reduce :
    (∀ k n : ℕ, 1 ≤ k → k ≤ n → IID.ratioInf k (n+1) ≤ IID.ratioInf k n) ↔
      (∀ m k : ℕ, (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ window →
        IID.ratioInf k (k+m) ≤ IID.ratioInf k (k+m-1)) := by
  constructor
  · intro a m i h
    obtain ⟨⟨l,_,g,_⟩,_⟩ := mem_window.mp h
    have b := a i (i+m-1) (by omega) (by omega)
    rwa [show i+m-1+1=i+m by omega] at b
  intro a i t hi ht
  by_cases h : (⟨t+1-i,i⟩ : Σ _m : ℕ, ℕ) ∈ window
  · have u := a (t+1-i) i h
    rwa [show i+(t+1-i)=t+1 by omega,Nat.add_sub_cancel] at u
  exact (outside w hi ht h).le

end Prophet58.Dilation
