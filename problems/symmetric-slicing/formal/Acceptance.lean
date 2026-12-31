import Slicing
import TrapCheck

/-! Independent witnesses and consumer-level tensor checks. -/
noncomputable section
open MeasureTheory Filter Slicing.Trap TrapCheck
namespace Acceptance
variable {d : ℕ}

def hull (X : Fin d → Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y | ∃ a : Fin d → ℝ, (∑ i, |a i|) ≤ 1 ∧ (∑ i, a i • X i) = y}

def trial (d : ℕ) : Measure ((Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :=
  (Measure.pi fun _ : Fin d => U d).prod ((U d).prod (U d))

def hits (d : ℕ) : Set ((Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :=
  {w | (∀ i, w.1 i ∈ Q d) ∧ w.2.1 ∈ hull w.1 ∧ w.2.2 ∈ hull w.1}

theorem eq_hull (X : Fin d → Fin d → ℝ) : hull X = spanSet X := by
  ext y
  simp only [hull, spanSet, cross, Set.mem_image, Set.mem_ofPred_eq, basis_apply]

theorem eq_hits (d : ℕ) : hits d = witnessed d := by
  ext w
  simp only [hits, witnessed, Q_eq, eq_hull, allIn, Set.mem_ofPred_eq, Set.mem_univ_pi]

theorem eq_trial (d : ℕ) : trial d = experiment d := by
  rw [trial, U_eq]
  rfl

theorem positive_conditioning (d : ℕ) :
    IsProbabilityMeasure (trial d) ∧ MeasurableSet (hits d) ∧
    0 < (trial d).real (hits d) := by
  rw [eq_trial, eq_hits, witnessed_prob]
  exact ⟨by unfold experiment; infer_instance, witnessed_measurable d, witnessMass_pos d⟩

theorem conditioning_statement {A : Set (Fin d → Fin d → ℝ)} (h : MeasurableSet A) :
    (trial d).real (hits d ∩ Prod.fst ⁻¹' A) / (trial d).real (hits d) =
      (tilted d).real A := by
  rw [eq_hits, eq_trial, tilted_eq]
  exact witnessed_conditional h

theorem all_points_statement {A : Set (Fin d → ℝ)} (h : body A) :
    (trial d).real (hits d ∩ (event d A ×ˢ A ×ˢ A)) / (trial d).real (hits d) =
      (tilted d).real (event d A) := by
  rw [eq_hits, eq_trial, tilted_eq, event_eq]
  exact ((body_iff A).mp h).witnessed_trap

/-- The powers of a density on real coordinate space. The bound is
a hypothesis, as are the centering and moment assumptions. -/
theorem powers_statement (hd : 0 < d) (f : (Fin d → ℝ) → ℝ)
    (_hpos : ∀ x, 0 ≤ f x)
    (hf : Integrable f volume) (hm : (∫ x, f x) = 1)
    (hh : Integrable (fun x => f x * Real.log (f x)) volume)
    (hz : ∀ i, (∫ x, f x * x i) = 0)
    (_h1 : ∀ i, Integrable (fun x => f x * x i) volume)
    (_h2 : ∀ i j, Integrable (fun x => f x * (x i * x j)) volume)
    (err : ℕ → ℝ)
    (small : Tendsto (fun n : ℕ => err n / (n : ℝ)) atTop (nhds 0))
    (bound : ∀ k : ℕ, 0 < k →
      let F := fun x : Fin k → Fin d → ℝ => ∏ a, f (x a)
      let m := Measure.pi fun _ : Fin k => (volume : Measure (Fin d → ℝ))
      let C : Matrix (Fin d × Fin k) (Fin d × Fin k) ℝ :=
        Matrix.of fun i j => ∫ x, F x * (x i.2 i.1 * x j.2 j.1) ∂m
      Real.log C.det + ((d*k : ℕ) : ℝ) * Real.log 12
        - 2 * (-(∫ x, F x * Real.log (F x) ∂m)) ≤ err (d*k)) :
    Real.log (Matrix.of fun i j => ∫ x, f x * (x i * x j)).det + (d : ℝ) * Real.log 12 ≤
      2 * (-(∫ x, f x * Real.log (f x))) :=
  Slicing.Amplify.entropy_amplification volume f id hd hm hf hh hz err small bound

#print axioms Slicing.Trap.span_mass
#print axioms Slicing.Trap.Body.span_subset
#print axioms Slicing.Trap.witnessed_law
#print axioms Slicing.Trap.witnessed_prob
#print axioms Slicing.Trap.witnessed_conditional
#print axioms Slicing.Trap.Body.witnessed_trap
#print axioms Slicing.Amplify.tensor_mass
#print axioms Slicing.Amplify.entropy_tensor
#print axioms Slicing.Amplify.tensor_mean_zero
#print axioms Slicing.Amplify.tensor_moments
#print axioms Slicing.Amplify.second_tensor
#print axioms Slicing.Amplify.logdet_tensor
#print axioms Slicing.Amplify.entropy_amplification
#print axioms positive_conditioning
#print axioms conditioning_statement
#print axioms all_points_statement
#print axioms powers_statement
end Acceptance
