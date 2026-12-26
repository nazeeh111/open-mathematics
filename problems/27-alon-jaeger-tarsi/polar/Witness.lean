import Branch
import Mathlib.Data.Matrix.Mul

/-!
For a fixed matrix the ability to avoid each additional nonzero
linear form is equivalent to spanning by the ordinary witnesses.
This does not use invertibility, or any hypothesis about an AJT bound.
-/
namespace AJT.Polar
open Module LinearMap

theorem separate_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Set V) :
    (∀ f : V →ₗ[K] K, f ≠ 0 → ∃ v ∈ S, f v ≠ 0) ↔
    Submodule.span K S = ⊤ := by
  classical
  let T := Submodule.span K S
  constructor
  · intro h
    have hz : T.dualAnnihilator = ⊥ := by
      refine le_bot_iff.mp ?_
      intro f hf
      change f = 0
      apply Classical.byContradiction
      intro hn
      obtain ⟨v, hv, hne⟩ := h f hn
      exact hne ((Submodule.mem_dualAnnihilator _).mp hf v (Submodule.subset_span hv))
    have d := annDim T
    rw [hz, finrank_bot, add_zero] at d
    exact Submodule.eq_top_of_finrank_eq d
  · intro h f hn
    apply Classical.byContradiction
    intro bad
    have hs : S ⊆ (ker f : Set V) := by
      intro v hv
      apply LinearMap.mem_ker.mpr
      apply Classical.byContradiction
      exact fun hne => bad ⟨v, hv, hne⟩
    have ht := Submodule.span_le.mpr hs
    rw [h] at ht
    exact hn (LinearMap.ker_eq_top.mp (top_le_iff.mp ht))

theorem witness_span {K ι : Type} [Field K] [Fintype ι] (A : Matrix ι ι K) :
    (∀ f : (ι → K) →ₗ[K] K, f ≠ 0 →
      ∃ x : ι → K, ((∀ i, x i ≠ 0) ∧ (∀ i, (A.mulVec x) i ≠ 0)) ∧ f x ≠ 0) ↔
    Submodule.span K {x : ι → K | (∀ i, x i ≠ 0) ∧ (∀ i, (A.mulVec x) i ≠ 0)} = ⊤ :=
  separate_iff _

#print axioms separate_iff
#print axioms witness_span
end AJT.Polar
