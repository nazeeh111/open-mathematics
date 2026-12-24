import Cubic.Facts
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Relate the edge-set model to Mathlib's finite simple graphs. -/
noncomputable section
namespace Cubic
open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Any numbering of V may be used to choose one orientation per edge. -/
noncomputable def orient (label : V ≃ Fin (Fintype.card V)) : Edges V :=
  (univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2 ∧ label e.1 < label e.2

variable (label : V ≃ Fin (Fintype.card V))

theorem orient_simple : (orient G label).Simple := by
  intro e he
  obtain ⟨_,hadj,hlt⟩ := mem_filter.mp he
  refine ⟨hadj.ne, fun h => ?_⟩
  exact (not_lt_of_ge hlt.le) (mem_filter.mp h).2.2

theorem orient_adj (v w : V) : (orient G label).Adj v w ↔ G.Adj v w := by
  simp only [Edges.Adj, orient, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨h,_⟩ | ⟨h,_⟩)
    · exact h
    · exact h.symm
  · intro h
    rcases lt_or_gt_of_ne (label.injective.ne h.ne) with h'|h'
    · exact Or.inl ⟨h,h'⟩
    · exact Or.inr ⟨h.symm,h'⟩

variable [DecidableEq V]

theorem orient_degree (v : V) : (orient G label).deg v = G.degree v := by
  have h : (orient G label).nbr v = G.neighborFinset v := by
    ext w
    rw [Edges.mem_nbr, orient_adj, SimpleGraph.mem_neighborFinset]
  rw [← Edges.card_nbr (orient_simple G label), h]
  exact G.card_neighborFinset_eq_degree v

theorem orient_cubic (h : G.IsRegularOfDegree 3) : (orient G label).CubicGraph :=
  fun v => (orient_degree G label v).trans (h v)

end Cubic
