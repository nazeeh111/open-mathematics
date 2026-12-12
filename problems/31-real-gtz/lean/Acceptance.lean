import GTZ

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
