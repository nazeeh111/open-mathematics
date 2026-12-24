import Cubic.SpecFourCore
import Cubic.NormPart

/-! Removing a complete four-vertex component can only increase the partition function. -/

noncomputable section
namespace Cubic

open Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {E : Edges V} {W : Matrix S S ℝ} {μ : S → ℝ}

/-- Replace a K₄ component carrying μ by four isolated vertices. -/
theorem remove_four (h : Normal W μ) (he : E.Simple) (m : V → S → ℝ)
    (hm : ∀ v i, 0 ≤ m v i) (D : Finset V) (hc : D.card = 4)
    (hd : ∀ u ∈ D, ∀ v, E.Adj u v ↔ v ∈ D ∧ u ≠ v) (hu : ∀ u ∈ D, m u = μ) :
    part E W m ≤ part (E.filter (fun e => e.1 ∉ D ∧ e.2 ∉ D)) W m := by
  have hrestore : (fun v => if v ∈ D then μ else m v) = m := by
    funext v
    by_cases hv : v ∈ D
    · rw [if_pos hv, hu v hv]
    · rw [if_neg hv]
  rw [Spec.clique_component (μ := μ) (fun hs => part_drop hs h.symm h.prob)
    he m μ D hd hu, hrestore, hc]
  apply mul_le_of_le_one_left _ (Spec.clique_four h)
  exact sum_nonneg fun f _ => mul_nonneg
    (prod_nonneg fun v _ => hm v (f v))
    (prod_nonneg fun _ _ => h.nonneg _ _)

end Cubic
