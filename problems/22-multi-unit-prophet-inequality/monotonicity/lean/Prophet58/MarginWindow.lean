import Prophet58.MarginDomain
import Prophet58.MarginPairs
import Prophet58.MarginCount

/-! Explicit consequences in the original model without the two
calculations of local upper bounds on deletion costs. -/
namespace Prophet58
noncomputable section

namespace Margin
attribute [local irreducible] pairs

theorem number_of_pairs : pairs.card = 373891935 := card_eq.trans total_checked

theorem endpoints :
    (⟨2812,22495⟩ : Σ _m : ℕ, ℕ) ∈ pairs ∧
    (⟨124999,2551⟩ : Σ _m : ℕ, ℕ) ∈ pairs := by
  rw [mem_pairs,mem_pairs]
  unfold rangeTest
  decide +kernel

end Margin
namespace IID
open Margin
attribute [local irreducible] pairs
variable {k n : ℕ}

theorem outside_pairs (hk : 1 ≤ k) (ht : k ≤ n)
    (h : (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∉ pairs) :
    ratioInf k (n+1) < ratioInf k n := by
  by_contra e
  exact h ((mem_pairs (m:=n+1-k) (k:=k)).mpr (restrict_domain hk ht e))

theorem outer_strict (hk : 1 ≤ k) (ht : k ≤ n)
    (h : 22496 ≤ k ∨ 127551 ≤ n+1 ∨ 125000 ≤ n+1-k) :
    ratioInf k (n+1) < ratioInf k n := by
  apply outside_pairs hk ht
  intro hc
  have u := (mem_pairs (m:=n+1-k) (k:=k)).mp hc
  have a := short_domain u
  have t := u.2.1
  omega

theorem outer_private {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hk : 1 ≤ k) (ht : k ≤ n)
    (h : 22496 ≤ k ∨ 127551 ≤ n+1 ∨ 125000 ≤ n+1-k) :
    seededValue ν k (n+1) < seededValue ν k n := by
  rw [seeded_original,seeded_original]
  exact outer_strict hk ht h

theorem restrict_weak :
    (∀ k n : ℕ, 1 ≤ k → k ≤ n → ratioInf k (n+1) ≤ ratioInf k n) ↔
      (∀ m k : ℕ, (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs →
        ratioInf k (k+m) ≤ ratioInf k (k+m-1)) := by
  constructor
  · intro a m i h
    obtain ⟨l,_,g,_⟩ := (mem_pairs (m:=m) (k:=i)).mp h
    have b := a i (i+m-1) (by omega) (by omega)
    rwa [show i+m-1+1=i+m by omega] at b
  intro a i t hi ht
  by_cases h : (⟨t+1-i,i⟩ : Σ _m : ℕ, ℕ) ∈ pairs
  · have u := a (t+1-i) i h
    rwa [show i+(t+1-i)=t+1 by omega,Nat.add_sub_cancel] at u
  exact (outside_pairs hi ht h).le

end IID
end
end Prophet58
