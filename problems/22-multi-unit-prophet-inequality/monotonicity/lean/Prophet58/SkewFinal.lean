import Prophet58.SkewApply
import Prophet58.SkewCount
import Prophet58.BoundaryComplete

/-! Express the residual comparison in terms of the original infima,
including the separate reduction for small rejection budgets. -/
namespace Prophet58.IID
noncomputable section
open Real MeasureTheory Skew

attribute [local irreducible] Dilation.window Dilation.budget Skew.residual
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
variable {k n : ℕ}

theorem skew_long (hk : 1 ≤ k) (ht : k ≤ n) (h : 24245 ≤ n+1 ∨ 23603 ≤ n+1-k) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) :=
  all_slots hk ht h

theorem skew_long_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hk : 1 ≤ k) (ht : k ≤ n)
    (h : 24245 ≤ n+1 ∨ 23603 ≤ n+1-k) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      seededValue ν k n-seededValue ν k (n+1) := by
  rw [seeded_original,seeded_original]
  exact skew_long hk ht h

theorem skew_outside (hk : 1 ≤ k) (ht : k ≤ n)
    (a : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∉ Skew.residual) :
    ratioInf k (n+1) < ratioInf k n := by
  classical
  apply Classical.byContradiction
  intro e
  have v : (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∈ Dilation.window := by
    apply Classical.byContradiction
    intro b
    exact e (outside_window hk ht b)
  obtain ⟨⟨u,t,p,z⟩,l⟩ := Dilation.mem_window.mp v
  obtain ⟨b,c,_⟩ := (Margin.last_iff u).mp z
  have d : 18 ≤ n+1-k := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have x := through_seventeen hk ht (by omega)
    have g : 0 ≤ 1/(400*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) := by positivity
    exact e (sub_pos.mp (g.trans_lt x))
  have y : k*(n+1-k) < 625*(n+1) := by
    apply Classical.byContradiction
    intro s
    push_neg at s
    exact e (skew_decreasing hk ht ((natural_iff ht).mpr s))
  apply a
  rw [mem_residual]
  exact ⟨d,t,p,b,c,by rwa [show k+(n+1-k)=n+1 by omega],l⟩

theorem skew_reduction :
    (∀ k n : ℕ, 1 ≤ k → k ≤ n → ratioInf k (n+1) ≤ ratioInf k n) ↔
      (∀ k m : ℕ, (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ Skew.residual →
        ratioInf k (k+m) ≤ ratioInf k (k+m-1)) := by
  constructor
  · intro a i m h
    obtain ⟨l,_,g,_⟩ := mem_residual.mp h
    have b := a i (i+m-1) (by omega) (by omega)
    rwa [show i+m-1+1=i+m by omega] at b
  intro a i t hi ht
  by_cases h : (⟨i,t+1-i⟩ : Σ _k : ℕ, ℕ) ∈ Skew.residual
  · have u := a i (t+1-i) h
    rwa [show i+(t+1-i)=t+1 by omega,Nat.add_sub_cancel] at u
  exact (skew_outside hi ht h).le

end
end Prophet58.IID
