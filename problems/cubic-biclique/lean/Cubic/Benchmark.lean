import Cubic.Bounds

/-! Identify both sides using the same unordered-edge partition sum
and Mathlib's complete bipartite graph. -/
noncomputable section
namespace Cubic
open scoped Classical
variable {V S : Type*} [Fintype V] [Fintype S] {H : Matrix S S ℝ}

theorem mathlib_benchmark (hs : ∀ i j, H i j = H j i) :
    Z K33 H = graphZ (completeBipartiteGraph (Fin 3) (Fin 3)) H hs := by
  apply graphZ_eq hs K33_simple
  intro v w
  cases v <;> cases w <;> simp [K33,bip,Edges.Adj,completeBipartiteGraph]

theorem simple_adapter (G : SimpleGraph V) (h3 : G.IsRegularOfDegree 3)
    (hs : ∀ i j, H i j = H j i)
    (hb : ∀ E : Edges V, E.Simple → E.CubicGraph → Z E H ^ 6 ≤ Z K33 H ^ Fintype.card V) :
    graphZ G H hs ^ 6 ≤
      graphZ (completeBipartiteGraph (Fin 3) (Fin 3)) H hs ^ Fintype.card V := by
  let l := Fintype.equivFin V
  have q := hb _ (orient_simple G l) (orient_cubic G l h3)
  rw [graphZ_eq hs (orient_simple G l) (orient_adj G l), mathlib_benchmark hs] at q
  exact q

end Cubic
