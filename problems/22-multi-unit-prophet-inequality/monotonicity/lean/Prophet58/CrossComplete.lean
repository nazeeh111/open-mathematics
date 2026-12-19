import Prophet58.CrossTransfer
import Prophet58.Seed

/-! Exact adjacent comparisons for infima of ordinary laws.
The time index n below is the shorter horizon. The theorem includes
calibrated functionals at both horizons and has no hypotheses about
optimizers, cutoffs, limiting laws or the sign of the difference. -/
namespace Prophet58
noncomputable section

namespace Crossing

def Forward (k n : ℕ) (r s : ℝ) (R : Sum) (f : ℝ → ℝ) : Prop :=
  let h := ((n+1:ℕ):ℝ)⁻¹
  let Q := R (defect (lengthen f h) (up f h))
  Q = residual k n (n+1) r s f (up f h) ∧
    nonnegativeSteps (forward f h) (n+1) ∧ R (localCost (forward f h)) ≤ Q

def Backward (k n : ℕ) (r s : ℝ) (S : Sum) (g : ℝ → ℝ) : Prop :=
  let h := (n:ℝ)⁻¹
  let Q := S (defect (shorten g h) (down g h))
  Q = residual k (n+1) n s r g (down g h) ∧
    S (localCost (backward g h)) ≤ Q ∧
    S (energy g h) ≤ g 1^2 + 2*g 1*S (unpaid g h)

def Comparison (k n : ℕ) (r s : ℝ) : Prop :=
  ∃ (S R : Sum), Calibrated k n r S ∧ Calibrated k (n+1) s R ∧
    (∃ f, Optimal k n r f) ∧ (∃ g, Optimal k (n+1) s g) ∧
    (∀ f, Optimal k n r f → S (defect (Threshold.dp f) f) = 0 ∧ Forward k n r s R f) ∧
    (∀ g, Optimal k (n+1) s g → R (defect (Threshold.dp g) g) = 0 ∧ Backward k n r s S g)

theorem finite {k n : ℕ} (hk : 1 ≤ k) (hn : k < n) :
    Comparison k n (val k n) (val k (n+1)) := by
  obtain ⟨f,S,o,s⟩ := both hk hn
  obtain ⟨g,R,p,r⟩ := both hk (show k < n+1 by omega)
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 1 < ((n+1:ℕ):ℝ) := by rw [Nat.cast_succ]; linarith
  refine ⟨S,R,s,r,⟨f,o⟩,⟨g,p⟩,?_,?_⟩
  · intro F h
    exact ⟨reward_attained h s,forward_identity h r rfl,forward_pair h.base r.visits h1 rfl⟩
  · intro G h
    exact ⟨reward_attained h r,backward_identity h s h0 rfl,backward_pair h.base s.visits h0 rfl⟩

end Crossing

namespace IID
variable {k n : ℕ}

theorem crossing (hk : 1 ≤ k) (hn : k < n) :
    Crossing.Comparison k n (ratioInf k n) (ratioInf k (n+1)) := by
  rw [original hn.le,original (by omega : k ≤ n+1)]
  exact Crossing.finite hk hn

theorem crossing_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hk : 1 ≤ k) (hn : k < n) :
    Crossing.Comparison k n (seededValue ν k n) (seededValue ν k (n+1)) := by
  rw [seeded_original,seeded_original]
  exact crossing hk hn

end IID
end
end Prophet58
