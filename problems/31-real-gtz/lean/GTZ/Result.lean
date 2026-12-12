import GTZ.Canonical
import GTZ.Sharp
import GTZ.Sound
import GTZ.FrontierProof

/-!
Top-level statements for a real six-by-three isometry. In the universal
results, the sole external input is positivity of the integer returned
by the finite traversal. The example and the converse for matched
coordinates are unconditional.
-/
noncomputable section
namespace GTZ
open Matrix

def select (π : Split) : Fin 3 ↪ Fin 6 :=
  ⟨fun i => π (.inl i), fun _ _ e => Sum.inl.inj (π.injective e)⟩

theorem row_selection (h : 0 < Grid.check 121)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ x : Fin 3 → ℝ,
      x ⬝ᵥ x ≤ 6 * (((U.submatrix f id) *ᵥ x) ⬝ᵥ ((U.submatrix f id) *ᵥ x)) :=
  (real_six_three_of_check h U hU).elim fun π hπ => ⟨select π,hπ⟩

theorem strict_selection (h : 0 < Grid.check 121)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1)
    (hs : ∀ i j, i ≠ j → ∀ t : ℝ, U i ≠ t • U j) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ x : Fin 3 → ℝ, x ≠ 0 →
      x ⬝ᵥ x < 6 * (((U.submatrix f id) *ᵥ x) ⬝ᵥ ((U.submatrix f id) *ᵥ x)) :=
  (strict_of_box_cover (Grid.box_cover_of_check h) U hU hs).elim fun π hπ => ⟨select π,hπ⟩

theorem gram_identity (A : Mat) (x : V) :
    x ⬝ᵥ ((((6:ℝ) • (Aᵀ * A)) - 1) *ᵥ x) = 6 * energy (A *ᵥ x) - energy x := by
  simp only [sub_mulVec,smul_mulVec_assoc,one_mulVec,← mulVec_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,dotProduct_mulVec x Aᵀ,vecMul_transpose,energy]

theorem gram_nonnegative (h : 0 < Grid.check 121)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ x : Fin 3 → ℝ,
      0 ≤ x ⬝ᵥ (((6:ℝ) • ((U.submatrix f id)ᵀ * U.submatrix f id) - 1) *ᵥ x) :=
  (row_selection h U hU).elim fun f hf =>
    ⟨f,fun x => (sub_nonneg.mpr (hf x)).trans (gram_identity _ x).ge⟩

theorem equality_test (h : 0 < Grid.check 121) (U : Rows) (hU : Uᵀ * U = 1) :
    ¬ Strict U ↔ RealizesModel U :=
  iff_model (Grid.box_cover_of_check h) U hU

theorem equality_charts (h : 0 < Grid.check 121) (U : Rows) (hU : Uᵀ * U = 1) :
    ¬ Strict U ↔ Classified U :=
  (equality_test h U hU).trans (model_iff_classified U)

theorem equality_everywhere (h : 0 < Grid.check 121) (U : Rows) (hU : Uᵀ * U = 1)
    (hn : ¬ Strict U) (σ : Split) (hd : (topRows U σ).det ≠ 0) : Tight U σ :=
  all_tight _ hU ((equality_test h U hU).mp hn) σ hd

/-- The same quadratic form follows by checking the jobs in any initial
partition. The native replay uses the value 12 for d. -/
theorem gram_of_jobs (d : Nat)
    (h : ∀ j ∈ (Grid.Frontier.plan d Grid.start 121).jobs, 0 < j.run)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ x : Fin 3 → ℝ,
      0 ≤ x ⬝ᵥ (((6:ℝ) • ((U.submatrix f id)ᵀ * U.submatrix f id) - 1) *ᵥ x) :=
  gram_nonnegative (Grid.Frontier.check_decomposed d 121 h).1 U hU

end GTZ
