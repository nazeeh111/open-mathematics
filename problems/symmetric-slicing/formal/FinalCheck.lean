import Acceptance
import Correlation
import Powers
import Endpoint

/-! The exported combined statements are written with the separate
consumer's concrete probability spaces, events and entropy integral. -/
noncomputable section
open scoped Pointwise
open Filter MeasureTheory Slicing.Trap TrapCheck Acceptance
namespace FinalCheck
variable {d : ℕ}

theorem hit_probability (hd : 0 < d) :
    (trial d).real (hits d) = 1 / ((3 : ℝ)^d * d.factorial) := by
  rw [eq_trial, eq_hits]
  exact witness_probability hd

theorem hit_correlation {K : Set (Fin d → ℝ)} (h : body K) :
    (trial d).real (hits d ∩ (event d K ×ˢ K ×ˢ K)) /
      ((trial d).real (hits d) * (trial d).real (event d K ×ˢ K ×ˢ K)) =
        Real.exp (-2 * gap (K ∩ Q d)) := by
  rw [eq_hits, eq_trial, event_eq, gap_eq, Q_eq]
  exact ((body_iff _).mp h).correlation_ratio

/-- The sublinear error is on the logarithm of the actual probability
ratio. The right hand side uses the Lebesgue density and covariance
on K itself. This is an equivalence of assertions in all dimensions. -/
theorem amplification_statement :
    (∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => err n / (n : ℝ)) atTop (nhds 0) ∧
      ∀ d : ℕ, 0 < d → ∀ K : Set (Fin d → ℝ), body K →
        Real.log ((tilted d).real (event d K) /
          (Measure.pi fun _ : Fin (d + 2) => U d).real (event (d + 2) K)) ≤ err d)
    ↔ (∀ d : ℕ, 0 < d → ∀ K : Set (Fin d → ℝ), body K → 0 ≤ gap K) := by
  simp only [body_iff, gap_eq, tilted_eq, U_eq, event_eq]
  exact sublinear_iff_geometric

/-- An exponential violation in every power results from a single
body on which the sign of the entropy inequality fails. -/
theorem violation_amplifies {K : Set (Fin d → ℝ)} (h : body K) (bad : gap K < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k →
      ∃ A : Set (Fin (d*k) → ℝ), body A ∧
        (tilted (d*k)).real (event (d*k) A) /
          (Measure.pi fun _ : Fin (d*k+2) => U (d*k)).real (event (d*k+2) A) =
            Real.exp ((k : ℝ)*c) := by
  have hk := (body_iff K).mp h
  refine ⟨-2*gap K, by linarith, ?_⟩
  intro k _
  -- Use a copy small enough to fit in the unit cube in this dimension.
  obtain ⟨s,hs,_,he⟩ := (hk.cartesian k).realizes_ratio
  refine ⟨s • cart K k, (body_iff _).mpr ((hk.cartesian k).dilate hs), ?_⟩
  rw [tilted_eq, U_eq, event_eq, event_eq, he, hk.cart_gap, gap_eq]
  congr 1
  ring

#print axioms hit_probability
#print axioms hit_correlation
#print axioms amplification_statement
#print axioms violation_amplifies
end FinalCheck
