import GTZ.Theorem

/-! Downstream statements in the original row coordinates. -/
open GTZ Matrix
noncomputable section

example (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ v : Fin 3 → ℝ,
      0 ≤ v ⬝ᵥ (((6:ℝ) • ((U.submatrix f id)ᵀ * U.submatrix f id) - 1) *ᵥ v) :=
  GTZ.selection U hU

-- The same three-element set works for every vector, including at equality.
example (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ J : Finset (Fin 6), J.card = 3 ∧ ∀ v : Fin 3 → ℝ,
      (∑ j, (v j)^2) ≤ 6 * ∑ i ∈ J, (∑ j, U i j * v j)^2 := by
  obtain ⟨π, hπ⟩ := GTZ.bound U hU
  refine ⟨Finset.univ.map (GTZ.select π), ?_, ?_⟩
  · simp
  · intro v
    rw [Finset.sum_map]
    simp only [pow_two]
    exact hπ v

example (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1)
    (sep : ∀ i j, i ≠ j → ∀ t : ℝ, U i ≠ t • U j) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ v : Fin 3 → ℝ, v ≠ 0 →
      (∑ j, v j * v j) < 6 * ∑ i : Fin 3,
        (∑ j, U (f i) j * v j) * (∑ j, U (f i) j * v j) :=
  GTZ.strict_injection U hU sep

example (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsLeast {r : ℝ | ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ (Aᵀ * A) *ᵥ x = r • x} (leastGram A) :=
  leastGram_isLeast_eigenvalue A

example (U : Matrix (Fin 6) (Fin 3) ℝ) :
    IsGreatest (Set.range fun f : Fin 3 ↪ Fin 6 => leastGram (U.submatrix f id)) (m U) :=
  m_isGreatest_selection U

example (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    m U = 1 / 6 ↔
      ∃! t : Family, ∃ (e : Equiv.Perm (Fin 6)) (s : Fin 6 → ℝ) (Q : Mat),
        (∀ i, s i ^ 2 = 1) ∧ Qᵀ * Q = 1 ∧
        (Matrix.of fun i j => s i * U (e i) j) = t.rows * Q :=
  GTZ.equality U hU

example (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1)
    (h : m U = 1 / 6) (f : Fin 3 ↪ Fin 6) (hd : (U.submatrix f id).det ≠ 0) :
    leastGram (U.submatrix f id) = 1 / 6 :=
  attainment U hU h f hd

example (t : Family) : t.rowsᵀ * t.rows = 1 ∧ m t.rows = 1 / 6 :=
  ⟨t.isometry, (m_eq_iff _).mpr t.sharp⟩

example (r : ℝ) (hr : 1 / 6 < r) :
    ¬ ∀ U : Matrix (Fin 6) (Fin 3) ℝ, Uᵀ * U = 1 → r ≤ m U :=
  fun h => not_le_of_gt hr ((h Family.c.rows Family.c.isometry).trans
    ((m_eq_iff _).mpr Family.c.sharp).le)

#check GTZ.real_six_three
#check GTZ.sharp_value

/-- info: 'GTZ.Cert.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Cert.root

/-- info: 'GTZ.Cert.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Cert.sound

/-- info: 'GTZ.box_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.box_cover

/-- info: 'GTZ.leastGram_isLeast_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.leastGram_isLeast_eigenvalue

/-- info: 'GTZ.m_isGreatest_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.m_isGreatest_selection

/-- info: 'GTZ.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.lower

/-- info: 'GTZ.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.strict

/-- info: 'GTZ.equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.equality

/-- info: 'GTZ.equality_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.equality_normal_form

/-- info: 'GTZ.attainment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.attainment

/-- info: 'GTZ.sharp_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.sharp_value

/-- info: 'GTZ.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.selection

/-- info: 'GTZ.strict_injection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.strict_injection

/-- info: 'GTZ.Family.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Family.unique

/-- info: 'GTZ.Family.occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Family.occurs

/-- info: 'GTZ.orbit_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.orbit_sharp

/-- info: 'GTZ.real_six_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.real_six_three

#check GTZ.singular_values
#check GTZ.sharp_singular

/-- info: 'GTZ.leastSingular_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.leastSingular_spec

/-- info: 'GTZ.best_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.best_singular

/-- info: 'GTZ.singular_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.singular_values

/-- info: 'GTZ.sharp_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.sharp_singular
