import Mathlib.LinearAlgebra.Dimension.Constructions

namespace LocalReplacement

variable {K : Type*} [Field K]
variable {S : Type*} [AddCommGroup S] [Module K S]
variable {k l : ℕ}

/-- A subspace meeting every basis coordinate needs at least one generating
column on every basis line when all available columns lie on basis lines. -/
theorem card_le_of_basis_line_generators
    (b : Basis (Fin k) K S) (W : Submodule K S) (c : Fin l → S)
    (hline : ∀ t, ∃ i : Fin k, ∃ a : K, c t = a • b i)
    (hspan : W ≤ Submodule.span K (Set.range c))
    (hfull : ∀ i : Fin k, ∃ w ∈ W, b.equivFun w i ≠ 0) :
    k ≤ l := by
  classical
  choose line coeff hcoeff using hline
  have hsurj : Function.Surjective line := by
    intro i
    by_contra hi
    let q : S →ₗ[K] K := (LinearMap.proj i).comp b.equivFun.toLinearMap
    have hz : Submodule.span K (Set.range c) ≤ LinearMap.ker q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      have hne : line t ≠ i := fun ht => hi ⟨t, ht⟩
      change q (c t) = 0
      rw [hcoeff, map_smul]
      change coeff t * b.equivFun (b (line t)) i = 0
      simp [Basis.equivFun_self, hne]
    obtain ⟨w, hw, hwi⟩ := hfull i
    exact hwi (hz (hspan hw))
  simpa using Fintype.card_le_of_surjective line hsurj

/-- A replacement family of fewer than `k` admissible columns cannot span
the fully supported slice when the only admissible directions are the basis lines. -/
theorem no_smaller_replacement
    (b : Basis (Fin k) K S) (W : Submodule K S) (c : Fin l → S)
    (hl : l < k)
    (simple : S → Prop)
    (hclassification : ∀ x, simple x → ∃ i : Fin k, ∃ a : K, x = a • b i)
    (hc : ∀ t, simple (c t))
    (hfull : ∀ i : Fin k, ∃ w ∈ W, b.equivFun w i ≠ 0) :
    Submodule.span K (Set.range c) ≠ W := by
  intro h
  exact (not_le_of_gt hl)
    (card_le_of_basis_line_generators b W c (fun t => hclassification _ (hc t)) h.ge hfull)

#print axioms card_le_of_basis_line_generators
#print axioms no_smaller_replacement

end LocalReplacement
