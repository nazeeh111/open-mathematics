import GTZ.Theorem

open Matrix
namespace Referee

abbrev Frame := Matrix (Fin 6) (Fin 3) ℝ
abbrev Pick := Fin 3 ↪ Fin 6
abbrev Vec := Fin 3 → ℝ

def eigenvalues (U : Frame) (f : Pick) : Set ℝ :=
  {s | ∃ x : Vec, x ≠ 0 ∧
    ((U.submatrix f id)ᵀ * U.submatrix f id) *ᵥ x = s • x}

-- A single selected block has an actual least eigenvalue. Each other
-- block has an actual least eigenvalue no larger than that one.
theorem literal (U : Frame) (hu : Uᵀ * U = 1) :
    ∃ (f : Pick) (s : ℝ), IsLeast (eigenvalues U f) s ∧ 1/6 ≤ s ∧
      (∀ g : Pick, ∃ r, IsLeast (eigenvalues U g) r ∧ r ≤ s) ∧
      ((∀ i j, i ≠ j → ∀ c : ℝ, U i ≠ c • U j) → 1/6 < s) := by
  obtain ⟨f, hf⟩ := (GTZ.m_isGreatest_selection U).1
  refine ⟨f, GTZ.m U, ?_, GTZ.lower U hu, ?_, GTZ.strict U hu⟩
  · change GTZ.leastGram (U.submatrix f id) = GTZ.m U at hf
    rw [← hf]
    exact GTZ.leastGram_isLeast_eigenvalue _
  · exact fun g => ⟨_, GTZ.leastGram_isLeast_eigenvalue (U.submatrix g id),
      (GTZ.m_isGreatest_selection U).2 ⟨g,rfl⟩⟩

theorem no_negative_list (U : Frame) (hu : Uᵀ * U = 1) :
    ¬ (∀ f : Pick, ∃ x : Vec,
      x ⬝ᵥ (((6 : ℝ) • ((U.submatrix f id)ᵀ * U.submatrix f id) - 1) *ᵥ x) < 0) := by
  obtain ⟨f, hf⟩ := GTZ.selection U hu
  intro bad
  obtain ⟨x, hx⟩ := bad f
  exact not_lt_of_ge (hf x) hx

-- The seemingly minor replacement of ≥ by > is false.
theorem strict_countertest :
    ¬ (∀ U : Frame, Uᵀ * U = 1 →
       ∃ (f : Pick) (r : ℝ), IsLeast (eigenvalues U f) r ∧ 1/6 < r) := by
  obtain ⟨U,hU,eq⟩ := GTZ.sharp_value.1
  intro all
  obtain ⟨f,r,hr,gt⟩ := all U hU
  have hle : GTZ.leastGram (U.submatrix f id) ≤ GTZ.m U :=
    (GTZ.m_isGreatest_selection U).2 ⟨f,rfl⟩
  exact (not_lt_of_ge ((hr.2 (GTZ.leastGram_isLeast_eigenvalue _).1).trans
    (hle.trans_eq eq))) gt

end Referee
#print axioms Referee.literal
#print axioms Referee.no_negative_list
#print axioms Referee.strict_countertest
