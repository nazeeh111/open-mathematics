import GTZ.Least

/-! The least nonnegative singular value and the maximum over all row injections. -/
noncomputable section
namespace GTZ
open Matrix

def leastSingular (A : Mat) : ℝ := Real.sqrt (leastGram A)

theorem leastGram_nonneg (A : Mat) : 0 ≤ leastGram A :=
  (leastGram_attained A).elim fun x hx => hx.2 ▸ energy_nonneg (A *ᵥ x)

theorem leastSingular_spec (A : Mat) :
    IsLeast {s : ℝ | 0 ≤ s ∧ ∃ v : V, v ≠ 0 ∧ (Aᵀ * A) *ᵥ v = s^2 • v} (leastSingular A) := by
  have h := leastGram_isLeast_eigenvalue A
  constructor
  · refine ⟨Real.sqrt_nonneg _,?_⟩
    rw [leastSingular,Real.sq_sqrt (leastGram_nonneg A)]
    exact h.1
  · rintro s ⟨hs,hv⟩
    exact (Real.sqrt_le_sqrt (h.2 (show s^2 ∈ {r : ℝ | ∃ v : V, v ≠ 0 ∧
      (Aᵀ * A) *ᵥ v = r • v} from hv))).trans_eq (Real.sqrt_sq hs)

theorem best_singular (U : Rows) : IsGreatest
    (Set.range fun f : Fin 3 ↪ Fin 6 => leastSingular (U.submatrix f id)) (Real.sqrt (m U)) := by
  have h := m_isGreatest_selection U
  obtain ⟨f,hf⟩ := h.1
  refine ⟨⟨f,congrArg Real.sqrt hf⟩,?_⟩
  rintro s ⟨g,rfl⟩
  exact Real.sqrt_le_sqrt (h.2 ⟨g,rfl⟩)

theorem sqrt_sixth : Real.sqrt ((1:ℝ)/6) = 1 / Real.sqrt 6 := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]

theorem best_eq (U : Rows) : Real.sqrt (m U) = 1 / Real.sqrt 6 ↔ m U = 1 / 6 := by
  have hm : 0 ≤ m U := by
    obtain ⟨σ,h⟩ := (m_isGreatest U).1
    exact (leastGram_nonneg _).trans_eq h
  rw [← sqrt_sixth, Real.sqrt_inj hm (by norm_num)]

end GTZ
