import Cubic.FiniteGraph
import Cubic.BicGraph

/-! The partition function as a product over Mathlib's unordered
edges. Taking one representative per edge gives the identical sum. -/
noncomputable section
namespace Cubic
open Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]

/-- Weight of an unordered edge. Symmetry makes it well defined. -/
noncomputable def edgeWeight (H : Matrix S S ℝ) (hs : ∀ i j, H i j = H j i) (f : V → S) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun v w => H (f v) (f w),fun _ _ => hs _ _⟩

/-- Sum over assignments with no choice of orientation. -/
noncomputable def graphZ (G : SimpleGraph V) [Fintype G.edgeSet]
    (H : Matrix S S ℝ) (hs : ∀ i j, H i j = H j i) : ℝ :=
  ∑ f : V → S, ∏ e ∈ G.edgeFinset, edgeWeight H hs f e

theorem graphZ_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    {H : Matrix S S ℝ} (hs : ∀ i j, H i j = H j i)
    {E : Edges V} (he : E.Simple) (hadj : ∀ v w, E.Adj v w ↔ G.Adj v w) :
    Z E H = graphZ G H hs := by
  classical
  simp only [graphZ,Z,part,prod_const_one,one_mul]
  apply sum_congr rfl
  intro f _
  refine prod_bij (fun e _ => s(e.1,e.2)) ?_ ?_ ?_ ?_
  · rintro ⟨v,w⟩ h
    exact SimpleGraph.mem_edgeFinset.mpr ((hadj v w).mp (.inl h))
  · rintro ⟨v,w⟩ hvw ⟨a,b⟩ hab heq
    change s(v,w) = s(a,b) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact ((he _ hvw).2 hab).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro h
      rcases (hadj v w).mpr (SimpleGraph.mem_edgeFinset.mp h) with h | h
      · exact ⟨(v,w),h,rfl⟩
      · exact ⟨(w,v),h,Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩
  · exact fun _ _ => rfl

end Cubic
