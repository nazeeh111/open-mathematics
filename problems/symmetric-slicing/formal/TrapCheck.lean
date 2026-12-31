import TrapScale

/-!
# Acceptance checks

This module is compiled separately. It states the determinant integral and the
two sampling laws directly, using ordinary coordinate tuples, set membership,
Lebesgue measure and integrals. The fixed-dimensional statements are logical
equivalences. The equality direction for a linear image of the cube is proved.
-/

noncomputable section
open MeasureTheory Slicing.Trap
open scoped Pointwise
namespace TrapCheck

variable {d : ℕ}

/-- There is no dimension limit and the input need not be centered. -/
theorem integral_statement (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (h : ∀ i j, Integrable (fun x => x i * x j) μ) :
    Integrable (fun X : Fin d → Fin d → ℝ =>
      (Matrix.of fun i j => X j i).det ^ 2) (Measure.pi fun _ : Fin d => μ) ∧
    (∫ X : Fin d → Fin d → ℝ, (Matrix.of fun i j => X j i).det ^ 2
      ∂Measure.pi (fun _ : Fin d => μ)) =
    (Nat.factorial d : ℝ) * (Matrix.of fun i j => ∫ x, x i * x j ∂μ).det :=
  ⟨integrable_weight μ h, integral_weight μ h⟩

def Q (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, -(1/2 : ℝ) ≤ x i ∧ x i ≤ 1/2}
def U (d : ℕ) : Measure (Fin d → ℝ) := volume.restrict (Q d)
def tilted (d : ℕ) : Measure (Fin d → Fin d → ℝ) :=
  (Measure.pi fun _ : Fin d => U d).withDensity fun X =>
    ENNReal.ofReal ((Matrix.of fun i j => X j i).det ^ 2 /
      ((Nat.factorial d : ℝ) * (1/12 : ℝ) ^ d))
def event (n : ℕ) (A : Set (Fin d → ℝ)) : Set (Fin n → Fin d → ℝ) :=
  {X | ∀ i, X i ∈ A}

/-- The real-valued density, conditional law, means, covariance entries and
entropy are all spelled out to check the definitions used in the ratio. -/
def gap (B : Set (Fin d → ℝ)) : ℝ :=
  let f := B.indicator (fun _ => (volume.real B)⁻¹)
  let ν := (volume B)⁻¹ • (volume.restrict B)
  let m := fun i => ∫ x, x i ∂ν
  let C := Matrix.of fun i j => ∫ x, (x i - m i) * (x j - m j) ∂ν
  let h := -(∫ x, f x * Real.log (f x))
  h - Real.log C.det / 2 - (d : ℝ) * Real.log 12 / 2

theorem Q_eq (d : ℕ) : Q d = box d := by
  ext x
  simp only [Q, box, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]

theorem U_eq (d : ℕ) : U d = cube d := by
  rw [U, Q_eq, cube_eq]

theorem event_eq (n : ℕ) (A : Set (Fin d → ℝ)) : event n A = allIn n A := by
  ext X
  simp only [event, allIn, Set.mem_ofPred_eq, Set.mem_univ_pi]

theorem tilted_eq (d : ℕ) : tilted d = detLaw (cube d) := by
  rw [tilted, U_eq, detLaw, det_moment_cube]
  rfl

theorem gap_eq (B : Set (Fin d → ℝ)) : gap B = uniformGap B := rfl

theorem normalized (d : ℕ) : IsProbabilityMeasure (U d) ∧ IsProbabilityMeasure (tilted d) := by
  rw [U_eq, tilted_eq]
  exact ⟨inferInstance, inferInstance⟩

theorem ratio_statement {A : Set (Fin d → ℝ)}
    (hm : MeasurableSet A) (hs : ∀ x, -x ∈ A ↔ x ∈ A) (hp : 0 < (U d).real A) :
    (tilted d).real (event d A) /
      (Measure.pi fun _ : Fin (d + 2) => U d).real (event (d + 2) A) =
      Real.exp (-2 * gap (A ∩ Q d)) := by
  rw [U_eq] at hp
  rw [tilted_eq, event_eq, U_eq, event_eq, gap_eq, Q_eq]
  exact cube_trap_ratio_exp hm hs hp

def body (A : Set (Fin d → ℝ)) : Prop :=
  IsCompact A ∧ Convex ℝ A ∧ (∀ x, -x ∈ A ↔ x ∈ A) ∧ (interior A).Nonempty

theorem body_iff (A : Set (Fin d → ℝ)) : body A ↔ Body A := body_iff_interior.symm

theorem comparison_statement (d : ℕ) :
    (∀ A : Set (Fin d → ℝ), body A → 0 ≤ gap A) ↔
    (∀ A : Set (Fin d → ℝ), body A →
      (tilted d).real (event d A) ≤
      (Measure.pi fun _ : Fin (d + 2) => U d).real (event (d + 2) A)) := by
  simp only [body_iff, gap_eq, tilted_eq, U_eq, event_eq]
  exact uniform_iff_trapping d

theorem equality_statement (d : ℕ) :
    (∀ A : Set (Fin d → ℝ), body A →
      (gap A = 0 ↔ ∃ L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ), L '' Q d = A)) ↔
    (∀ A : Set (Fin d → ℝ), body A →
      ((tilted d).real (event d A) =
        (Measure.pi fun _ : Fin (d + 2) => U d).real (event (d + 2) A) ↔
       ∃ L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ), L '' Q d = A ∩ Q d)) := by
  simp only [body_iff, gap_eq, tilted_eq, U_eq, event_eq, Q_eq]
  exact equality_iff_trapping d

theorem parallelepiped_statement (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :
    gap (L '' Q d) = 0 := by
  rw [gap_eq, Q_eq]
  exact Parallelepiped.gap_eq_zero ⟨L, rfl⟩

/-- A numeric check of the normalizing integral in dimension two. -/
theorem two_dimensional_integral :
    (∫ X : Fin 2 → Fin 2 → ℝ, (Matrix.of fun i j => X j i).det ^ 2
      ∂Measure.pi (fun _ : Fin 2 => U 2)) = 1 / 72 := by
  rw [U_eq]
  change (∫ X, weight X ∂Measure.pi (fun _ : Fin 2 => cube 2)) = _
  rw [cube_integral_weight]
  norm_num [Nat.factorial]


/-- An actual positive-volume trap, the side-1/2 square inside the unit square.
Both sampling probabilities are exactly 1/256. -/
theorem half_square :
    (tilted 2).real (event 2 ((1 / 2 : ℝ) • Q 2)) = 1 / 256 ∧
    (Measure.pi fun _ : Fin 4 => U 2).real (event 4 ((1 / 2 : ℝ) • Q 2)) = 1 / 256 := by
  rw [tilted_eq, U_eq, Q_eq, event_eq, event_eq]
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hb := (box_body 2).dilate hc
  have hi : (1 / 2 : ℝ) • box 2 ⊆ box 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (box_body 2).convex.smul_mem_of_zero_mem (box_body 2).zero_mem hx
      ⟨hc.le, by norm_num⟩
  have hp : Parallelepiped (((1 / 2 : ℝ) • box 2) ∩ box 2) := by
    rw [Set.inter_eq_self_of_subset_left hi, parallelepiped_dilate_iff hc]
    exact ⟨LinearEquiv.refl ℝ _, Set.image_id _⟩
  have hu : (Measure.pi fun _ : Fin 4 => cube 2).real
      (allIn 4 ((1/2 : ℝ) • box 2)) = 1/256 := by
    rw [iid_allIn, cube_mass hb.measurable, Set.inter_eq_self_of_subset_left hi,
      volume_dilate hc, volumeReal_box]
    norm_num
  exact ⟨(hb.trap_equality_of_parallelepiped hp).trans hu, hu⟩

#print axioms Slicing.Trap.andreief
#print axioms Slicing.Trap.integrable_det_mul_det
#print axioms Slicing.Trap.integral_weight
#print axioms Slicing.Trap.null_trap
#print axioms Slicing.Trap.detLaw_probability
#print axioms Slicing.Trap.cube_integral_weight
#print axioms Slicing.Trap.cube_trap_iff
#print axioms Slicing.Trap.cube_trap_eq_iff
#print axioms Slicing.Trap.trap_violation_iff
#print axioms Slicing.Trap.moment_posDef
#print axioms Slicing.Trap.uniform_density_law
#print axioms Slicing.Trap.integrable_density_log
#print axioms Slicing.Trap.shannon_uniform
#print axioms Slicing.Trap.cube_trap_ratio_exp
#print axioms Slicing.Trap.cube_trap_threshold
#print axioms Slicing.Trap.body_iff_interior
#print axioms Slicing.Trap.Body.gap_linear
#print axioms Slicing.Trap.Body.realizes_ratio
#print axioms Slicing.Trap.Parallelepiped.gap_eq_zero
#print axioms Slicing.Trap.Body.trap_equality_of_parallelepiped
#print axioms Slicing.Trap.uniform_iff_trapping
#print axioms Slicing.Trap.equality_iff_trapping
#print axioms Slicing.Trap.Body.gap_iff_covariance_bound
#print axioms Slicing.Trap.Body.gap_inclusion
#print axioms Slicing.Trap.Body.gap_between
#print axioms Slicing.Trap.Body.gap_near_parallelepiped
#print axioms Slicing.Trap.interval_trap
#print axioms integral_statement
#print axioms normalized
#print axioms ratio_statement
#print axioms comparison_statement
#print axioms equality_statement
#print axioms parallelepiped_statement
#print axioms two_dimensional_integral
#print axioms half_square

end TrapCheck
