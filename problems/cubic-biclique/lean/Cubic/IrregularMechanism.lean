import Cubic.IrregularInput

/-! Restore the normalizing factors in the mixed trace of Section 6. -/
noncomputable section
namespace Cubic.Irregular
open Matrix Finset Rate

noncomputable def normalizer (d : ℕ) := mass (lawAt weights d)
noncomputable def spinLaw (d : ℕ) (i : Fin 6) := lawAt weights d i / normalizer d
noncomputable def sigmaAt (d : ℕ) := secondMoment vectors (spinLaw d)

theorem mass_pos (d : ℕ) : 0 < normalizer d :=
  sum_pos (fun i _ => pow_pos (weights_pos i) d) univ_nonempty

theorem law_pos (d : ℕ) (i : Fin 6) : 0 < spinLaw d i :=
  div_pos (pow_pos (weights_pos i) d) (mass_pos d)

theorem law_sum (d : ℕ) : ∑ i, spinLaw d i = 1 := by
  unfold spinLaw
  rw [← sum_div]
  exact div_self (mass_pos d).ne'

private theorem integrate_law (d : ℕ) (f : Fin 6 → ℝ) :
    av (spinLaw d) f = av (lawAt weights d) f / normalizer d := by
  simp only [av,spinLaw,div_mul_eq_mul_div,← sum_div]

private theorem integrate_div (m f : Fin 6 → ℝ) (c : ℝ) :
    av m (fun i => f i / c) = av m f / c := by
  simp only [av,← mul_div_assoc,← sum_div]

theorem law_center (d : ℕ) : Centred (dots vectors) (spinLaw d) := by
  intro i
  rw [integrate_law,centred_at d i,zero_div]

/-- The negative sign survives division by the original vertex masses. -/
theorem normalized_mixed :
    trace (sigmaAt 2 * sigmaAt 3 * sigmaAt 4) =
      -(8 * 22466248714 : ℝ) / (65536 * normalizer 2 * normalizer 3 * normalizer 4) := by
  unfold sigmaAt
  rw [← mixed_trace]
  have he : triangleTerm (dots vectors) (lawAt weights 2) (lawAt weights 3)
      (lawAt weights 4) = -(8 * 22466248714 / 65536 : ℝ) :=
    (mixed_trace _ _ _ _).trans mixed_value
  simp only [triangleTerm,integrate_law,integrate_div]
  unfold triangleTerm at he
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem sign_change :
    trace (sigmaAt 2 * sigmaAt 3 * sigmaAt 4) < 0 ∧
    (∀ d, 0 ≤ trace (sigmaAt d ^ 3)) := by
  constructor
  · rw [normalized_mixed]
    exact div_neg_of_neg_of_pos (by norm_num)
      (mul_pos (mul_pos (mul_pos (by norm_num) (mass_pos 2)) (mass_pos 3)) (mass_pos 4))
  · intro d
    have h (i : Fin 6) := (law_pos d i).le
    rw [pow_succ,pow_two]
    exact trace_nonnegative vectors h h h (Or.inl rfl)

/-- The leading correction for a triangle with these degree-dependent laws. -/
theorem normalized_graph (t : ℝ) :
    Z G (signedModel weights (dots vectors) t) /
        (normalizer 1 ^ 3 * normalizer 2 * normalizer 3 * normalizer 4) =
      1 - t ^ 3 * trace (sigmaAt 2 * sigmaAt 3 * sigmaAt 4) := by
  have hw : normalizer 1 = mass weights :=
    congrArg mass (show lawAt weights 1 = weights by funext i; simp [lawAt])
  rw [exact_expansion,← hw,normalized_mixed]
  change normalizer 1 ^ 3 * (normalizer 2 * normalizer 3 * normalizer 4 +
      t ^ 3 * (8 * 22466248714 / 65536)) / _ = _
  have h1 := (mass_pos 1).ne'
  have h2 := (mass_pos 2).ne'
  have h3 := (mass_pos 3).ne'
  have h4 := (mass_pos 4).ne'
  field_simp
  ring

end Cubic.Irregular
