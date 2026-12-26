import Prophet58.MarginWindow
import Prophet58.MarginRows
import Prophet58.MarginLocal

/-! Unconditional reduction to the specific local cost bounds in
the source archive. Entries are numerical claims about costs.
Their parameter domains and arithmetic consequences are kernel-checked. -/
namespace Prophet58.IID
noncomputable section
open Margin
attribute [local irreducible] pairs boxes5 boxes16

theorem receipt_reduction {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    1/(400*(n:ℝ))*Real.sqrt (k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) ∨ Excess boxes5 boxes16 k n :=
  alternative boxes5_ok boxes16_ok hk ht

theorem receipt_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    1/(400*(n:ℝ))*Real.sqrt (k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      seededValue ν k n-seededValue ν k (n+1) ∨ Excess boxes5 boxes16 k n := by
  rw [seeded_original,seeded_original]
  exact receipt_reduction hk ht

theorem local_error {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    ratioInf k (n+1) < ratioInf k n ∨
      (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs ∧ Failure boxes5 boxes16 k n := by
  by_cases h : ratioInf k (n+1) < ratioInf k n
  · exact .inl h
  exact .inr ⟨(mem_pairs (m:=n+1-k) (k:=k)).mpr (restrict_domain hk ht h),
    (localize boxes5_ok boxes16_ok hk ht).resolve_left h⟩

theorem local_tests {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    1/(400*(n:ℝ))*Real.sqrt (k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) ∨
      Excess boxes5 boxes16 k n ∧ Missing boxes5 boxes16 k n :=
  explicit_reduction boxes5_ok boxes16_ok hk ht

theorem strict_or_missing {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    ratioInf k (n+1) < ratioInf k n ∨
      (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs ∧
      Failure boxes5 boxes16 k n ∧ Missing boxes5 boxes16 k n := by
  rcases local_error hk ht with h|⟨a,b⟩
  · exact Or.inl h
  rcases local_tests hk ht with g|⟨_,d⟩
  · have v : (0:ℝ) < (n:ℝ)+1-k := by
      linarith only [show (k:ℝ) ≤ n by exact_mod_cast ht]
    have w : 0 < n := by omega
    exact Or.inl (sub_pos.mp (lt_trans (by positivity) g))
  exact Or.inr ⟨a,b,d⟩

theorem seeded_or_missing {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    seededValue ν k (n+1) < seededValue ν k n ∨
      (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs ∧
      Failure boxes5 boxes16 k n ∧ Missing boxes5 boxes16 k n := by
  rw [seeded_original,seeded_original]
  exact strict_or_missing hk ht

theorem polynomial_reduction {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    1/(400*(n:ℝ))*Real.sqrt (k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) ∨
      Excess boxes5 boxes16 k n ∧ Rejected boxes5 boxes16 k n := by
  rcases local_tests hk ht with h|⟨t,u⟩
  · exact .inl h
  exact .inr ⟨t,rejected u⟩

theorem strict_or_rejected {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    ratioInf k (n+1) < ratioInf k n ∨
      (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs ∧
      Failure boxes5 boxes16 k n ∧ Rejected boxes5 boxes16 k n := by
  rcases strict_or_missing hk ht with h|⟨s,t,u⟩
  · exact .inl h
  exact .inr ⟨s,t,rejected u⟩

theorem seeded_or_rejected {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    seededValue ν k (n+1) < seededValue ν k n ∨
      (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs ∧
      Failure boxes5 boxes16 k n ∧ Rejected boxes5 boxes16 k n := by
  rw [seeded_original,seeded_original]
  exact strict_or_rejected hk ht

theorem strict_or_cost_error {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    ratioInf k (n+1) < ratioInf k n ∨ Failure boxes5 boxes16 k n :=
  localize boxes5_ok boxes16_ok hk ht

theorem seeded_or_cost_error {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    seededValue ν k (n+1) < seededValue ν k n ∨ Failure boxes5 boxes16 k n := by
  rw [seeded_original,seeded_original]
  exact strict_or_cost_error hk ht

end
end Prophet58.IID
