import GTZ.Classes

open GTZ Matrix
noncomputable section

-- Restate the quadratic-form conclusion directly, without using GTZ.Bound.
example (h : ChartTest) (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ π : (Fin 3 ⊕ Fin 3) ≃ Fin 6, ∀ x : Fin 3 → ℝ,
      (∑ j, x j * x j) ≤ 6 * (∑ i : Fin 3,
        (∑ j, U (π (.inl i)) j * x j) * (∑ j, U (π (.inl i)) j * x j)) :=
  of_chart_test h U hU

-- The determinant test is unconditional for arbitrary real three-row blocks.
example (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : 0 < A.det ^ 2)
    (hD : 0 ≤ 125*A.det^2 - 25*adjacent A B + 5*adjacent B A - B.det^2)
    (hB : adjacent B A < 25*A.det^2) (v : Fin 3 → ℝ) :
    ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)) ≤ 5 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) :=
  good_block A B hV hD (Or.inr hB) v

example (A B : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hx : 5 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) < ((B *ᵥ x) ⬝ᵥ (B *ᵥ x))) :
    125*A.det^2 - 25*adjacent A B + 5*adjacent B A - B.det^2 ≤ 0 ∨
    10*A.det^2 ≤ adjacent A B ∧ 25*A.det^2 ≤ adjacent B A :=
  bad_block A B x hx

example (p : Fin 20 → ℝ) (r : Fin 20 → ℤ) (hmodel : r = refA ∨ r = refB ∨ r = refC)
    (h : Coordinates p) (hr : Region r p) :
    ∀ i, p i ^ 2 = (r i : ℝ) / 576 :=
  force_model hmodel h hr

example (h : Cover) (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ π : (Fin 3 ⊕ Fin 3) ≃ Fin 6, ∀ x : Fin 3 → ℝ,
      (x ⬝ᵥ x) ≤ 6 * ((topRows U π *ᵥ x) ⬝ᵥ (topRows U π *ᵥ x)) :=
  bound_of_cover h U hU

-- A strict negative control at the boundary of the spectral calculation.
-- An exchange matrix with just one nonzero row (2,1,0) has squared norm 5.
example : ∃ (C : Mat) (x : V),
    energy (C *ᵥ x) = 5 * energy x ∧ 4 * energy x < energy (C *ᵥ x) :=
  let v : V := fun i => if i = 0 then 2 else if i = 1 then 1 else 0
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  ⟨Matrix.of (fun i j => if i = 0 then v j else 0), v, by
    norm_num [energy, mulVec, dotProduct, Fin.sum_univ_three, v, of_apply, h20, h21]⟩

#print axioms GTZ.of_chart_test
#print axioms GTZ.bound_of_score
#print axioms GTZ.survives
#print axioms GTZ.force_model
#print axioms GTZ.score_zero
#print axioms GTZ.bound_of_cover
#print axioms GTZ.upper_cut
#print axioms GTZ.slack_cut
#print axioms GTZ.product_range
#print axioms GTZ.square_lift
#print axioms GTZ.closed_cut

-- The external computation occurs here in expanded form. The conclusion
-- mentions only a real isometry, an injection, and its quadratic form.
example (h : 0 < Grid.visit Grid.start 121)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ x : Fin 3 → ℝ,
      0 ≤ x ⬝ᵥ (((6:ℝ) • ((U.submatrix f id)ᵀ * U.submatrix f id) - 1) *ᵥ x) :=
  gram_nonnegative h U hU

example (h : 0 < Grid.visit Grid.start 121)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1)
    (hs : ∀ i j, i ≠ j → ∀ t : ℝ, U i ≠ t • U j) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ x : Fin 3 → ℝ, x ≠ 0 →
      (∑ j, x j * x j) < 6 * (∑ i : Fin 3,
        (∑ j, U (f i) j * x j) * (∑ j, U (f i) j * x j)) :=
  strict_selection h U hU hs

example (h : 0 < Grid.visit Grid.start 121)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    (¬ ∃ π : Split, ∀ x : V, x ≠ 0 → energy x < 6 * energy (topRows U π *ᵥ x)) ↔
      ∃ (π : Split) (X A : Mat), U = graph π X * A ∧ A.det ≠ 0 ∧
        ∃ (s : Axes) (t : Template), Signs (s.motion.act (signed X)) t.values :=
  equality_charts h U hU

-- Sharpness does not depend on the traversal.
example : ∃ U : Matrix (Fin 6) (Fin 3) ℝ, Uᵀ * U = 1 ∧
    (∃ π : Split, ∀ x : V, energy x ≤ 6 * energy (topRows U π *ᵥ x)) ∧
    ∀ π : Split, ∃ x : V, x ≠ 0 ∧ 6 * energy (topRows U π *ᵥ x) ≤ energy x :=
  Sharp.exact_example.elim fun U h =>
    ⟨U,h.1,h.2.1,fun π => Classical.byContradiction fun hn =>
      h.2.2 ⟨π,fun x hx => lt_of_not_ge (fun he => hn ⟨x,hx,he⟩)⟩⟩

#print axioms GTZ.Grid.box_cover_of_check
#print axioms GTZ.real_six_three_of_check
#print axioms GTZ.row_selection
/-- info: 'GTZ.gram_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.gram_nonnegative
/-- info: 'GTZ.strict_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.strict_selection
/-- info: 'GTZ.equality_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.equality_charts
/-- info: 'GTZ.equality_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.equality_everywhere
#print axioms GTZ.classified_are_tight
/-- info: 'GTZ.Sharp.exact_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Sharp.exact_example

-- The checkpointed traversal uses the unmodified visit function on every box.
example (h : ∀ j ∈ (Grid.Frontier.plan 12 Grid.start 121).jobs, 0 < Grid.visit j.box j.fuel)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ x : Fin 3 → ℝ,
      0 ≤ x ⬝ᵥ (((6:ℝ) • ((U.submatrix f id)ᵀ * U.submatrix f id) - 1) *ᵥ x) :=
  gram_of_jobs 12 h U hU

#print axioms GTZ.Grid.Frontier.check_decomposed
/-- info: 'GTZ.gram_of_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.gram_of_jobs

-- The four concrete representatives have no assumption on the finite tree.
example (t : Family) :
    t.rowsᵀ * t.rows = 1 ∧
    (∃ π : Split, ∀ x : V, energy x ≤ 6 * energy (topRows t.rows π *ᵥ x)) ∧
    ¬ (∃ π : Split, ∀ x : V, x ≠ 0 → energy x < 6 * energy (topRows t.rows π *ᵥ x)) :=
  ⟨t.isometry,t.sharp⟩

-- State the orbit explicitly in terms of the six original row labels.
example (h : 0 < Grid.visit Grid.start 121) (U : Matrix (Fin 6) (Fin 3) ℝ)
    (hU : Uᵀ * U = 1) :
    (¬ ∃ π : Split, ∀ x : V, x ≠ 0 → energy x < 6 * energy (topRows U π *ᵥ x)) ↔
      ∃! t : Family, ∃ (e : Equiv.Perm (Fin 6)) (s : Fin 6 → ℝ) (Q : Mat),
        (∀ i, s i ^ 2 = 1) ∧ Qᵀ * Q = 1 ∧
        (Matrix.of fun i j => s i * U (e i) j) = t.rows * Q :=
  four_classes h U hU

/-- info: 'GTZ.four_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.four_classes
#print axioms GTZ.Family.sharp
#print axioms GTZ.Family.unique
#print axioms GTZ.Family.occurs
