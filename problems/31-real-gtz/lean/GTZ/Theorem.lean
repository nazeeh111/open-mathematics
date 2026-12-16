import GTZ.Singular
import GTZ.Generated.Root

/-! The real six-row theorem. All finite verification is upstream of
`box_cover`. No hypothesis on a traversal occurs in the public results. -/
noncomputable section
namespace GTZ
open Matrix

theorem box_cover : BoxCover := Cert.cover Cert.root

theorem bound (U : Rows) (hU : Uᵀ * U = 1) : Bound U :=
  real_six_three_of_box_cover box_cover U hU

theorem lower (U : Rows) (hU : Uᵀ * U = 1) : 1 / 6 ≤ m U :=
  (le_m_iff U).mpr (bound U hU)

theorem strict (U : Rows) (hU : Uᵀ * U = 1) (hs : SixLines U) : 1 / 6 < m U :=
  (lt_m_iff U).mpr (strict_of_box_cover box_cover U hU hs)

theorem equality (U : Rows) (hU : Uᵀ * U = 1) :
    m U = 1 / 6 ↔ ∃! t : Family, Equivalent U t.rows := by
  rw [m_eq_iff]
  constructor
  · intro h
    have hm := (iff_model box_cover U hU).mp h.2
    obtain ⟨t,ht⟩ := classified_equivalent hU ((model_iff_classified U).mp hm)
    exact ⟨t,ht,fun _ hu => Family.unique hu ht⟩
  · exact fun h => h.exists.elim fun _ ht => orbit_sharp ht

theorem equality_normal_form (U : Rows) (hU : Uᵀ * U = 1) :
    m U = 1 / 6 ↔ Classified U := by
  rw [m_eq_iff, and_iff_right (bound U hU), iff_model box_cover U hU, model_iff_classified]

theorem attainment (U : Rows) (hU : Uᵀ * U = 1) (hm : m U = 1 / 6)
    (f : Fin 3 ↪ Fin 6) (hd : (U.submatrix f id).det ≠ 0) :
    leastGram (U.submatrix f id) = 1 / 6 := by
  obtain ⟨π,hπ⟩ := complete_split f f.injective
  have e : topRows U π = U.submatrix f id := Matrix.ext fun i j => by
    simp only [topRows,submatrix_apply,hπ]
  rw [← e] at hd ⊢
  exact (leastGram_eq_iff U π).mpr
    (classified_are_tight U hU ((equality_normal_form U hU).mp hm) π hd)

theorem sharp_value : IsLeast {v : ℝ | ∃ U : Rows, Uᵀ * U = 1 ∧ m U = v} (1 / 6) := by
  refine ⟨⟨Family.a.rows,Family.a.isometry,(m_eq_iff _).mpr Family.a.sharp⟩,?_⟩
  rintro v ⟨U,hU,rfl⟩
  exact lower U hU

theorem selection (U : Rows) (hU : Uᵀ * U = 1) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ x : V,
      0 ≤ x ⬝ᵥ (((6:ℝ) • ((U.submatrix f id)ᵀ * U.submatrix f id) - 1) *ᵥ x) :=
  (bound U hU).elim fun π hπ =>
    ⟨select π,fun x => (sub_nonneg.mpr (hπ x)).trans (gram_identity _ x).ge⟩

theorem strict_injection (U : Rows) (hU : Uᵀ * U = 1) (hs : SixLines U) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ x : V, x ≠ 0 →
      energy x < 6 * energy (U.submatrix f id *ᵥ x) :=
  ((lt_m_iff U).mp (strict U hU hs)).elim fun π hπ => ⟨select π,hπ⟩

theorem real_six_three (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    1 / 6 ≤ m U ∧
    (SixLines U → 1 / 6 < m U) ∧
    (m U = 1 / 6 ↔ ∃! t : Family, Equivalent U t.rows) ∧
    (m U = 1 / 6 → ∀ f : Fin 3 ↪ Fin 6, (U.submatrix f id).det ≠ 0 →
      leastGram (U.submatrix f id) = 1 / 6) :=
  ⟨lower U hU,strict U hU,equality U hU,attainment U hU⟩

/-- The sharp bound, strictness and full classification, in singular values. -/
theorem singular_values (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    (∃ f : Fin 3 ↪ Fin 6, 1 / Real.sqrt 6 ≤ leastSingular (U.submatrix f id)) ∧
    (SixLines U → ∃ f : Fin 3 ↪ Fin 6, 1 / Real.sqrt 6 < leastSingular (U.submatrix f id)) ∧
    (Real.sqrt (m U) = 1 / Real.sqrt 6 ↔ ∃! t : Family, Equivalent U t.rows) ∧
    (Real.sqrt (m U) = 1 / Real.sqrt 6 → ∀ f : Fin 3 ↪ Fin 6, (U.submatrix f id).det ≠ 0 →
      leastSingular (U.submatrix f id) = 1 / Real.sqrt 6) := by
  obtain ⟨f,hf⟩ := (best_singular U).1
  change leastSingular (U.submatrix f id) = Real.sqrt (m U) at hf
  refine ⟨⟨f,?_⟩,fun hs => ⟨f,?_⟩,(best_eq U).trans (equality U hU),?_⟩
  · rw [hf, ← sqrt_sixth]
    exact Real.sqrt_le_sqrt (lower U hU)
  · rw [hf, ← sqrt_sixth]
    exact Real.sqrt_lt_sqrt (by norm_num) (strict U hU hs)
  · intro h g hd
    rw [leastSingular, attainment U hU ((best_eq U).mp h) g hd, sqrt_sixth]

theorem sharp_singular : IsLeast
    {v : ℝ | ∃ U : Rows, Uᵀ * U = 1 ∧ Real.sqrt (m U) = v} (1 / Real.sqrt 6) := by
  refine ⟨⟨Family.a.rows, Family.a.isometry, (best_eq _).mpr ((m_eq_iff _).mpr Family.a.sharp)⟩,?_⟩
  rintro v ⟨U,hU,rfl⟩
  rw [← sqrt_sixth]
  exact Real.sqrt_le_sqrt (lower U hU)

end GTZ
