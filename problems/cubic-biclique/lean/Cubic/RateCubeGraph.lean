import Cubic.PackingDefs
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! The cube arranged in four disjoint pairs. The first two pairs
have both cross edges to each of the last two pairs. -/
noncomputable section
namespace Cubic.Rate
open Finset Edges Stability

noncomputable def cube : Edges (Fin 8) :=
  {(0,1),(2,3),(4,5),(6,7),(0,5),(1,4),(0,7),(1,6),(2,5),(3,4),(2,7),(3,6)}

theorem cube_valid : cube.Simple ∧ cube.CubicGraph ∧ cube.card = 12 := by
  unfold Simple CubicGraph
  decide

private theorem outside (v : Fin 8) : ¬ InK33 cube v := by
  let i : Fin 8 → Fin 8 := ![5,4,5,4,1,0,1,0]
  let j : Fin 8 → Fin 8 := ![2,3,0,1,6,7,4,5]
  let k : Fin 8 → Fin 8 := ![1,0,3,2,5,4,7,6]
  have hall : ∀ x, cube.Adj x (i x) ∧ cube.Adj (i x) (j x) ∧
      cube.Adj x (k x) ∧ ¬ cube.Adj (j x) (k x) := by
    unfold i j k
    decide
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hall v
  rintro ⟨A,B,hv,_,_,_,ha,hb⟩
  have hi : i v ∈ B := by rw [← ha v hv]; exact mem_nbr.mpr h₁
  have hj : j v ∈ A := by rw [← hb _ hi]; exact mem_nbr.mpr h₂
  apply h₄
  rw [← mem_nbr,ha _ hj,← ha v hv]
  exact mem_nbr.mpr h₃

theorem cube_outside : outsideCount cube = 8 := by
  classical
  simp [outsideCount,outside]

variable {S : Type*} [Fintype S]

noncomputable def fourPairs (S : Type*) :
    ((S × S) × (S × S) × (S × S) × (S × S)) ≃ (Fin 8 → S) where
  toFun p := ![p.1.1,p.1.2,p.2.1.1,p.2.1.2,p.2.2.1.1,p.2.2.1.2,p.2.2.2.1,p.2.2.2.2]
  invFun f := ((f 0,f 1),(f 2,f 3),(f 4,f 5),(f 6,f 7))
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

theorem cube_sum (F : (Fin 8 → S) → ℝ) :
    (∑ f, F f) = ∑ p, ∑ q, ∑ r, ∑ t, F (fourPairs S (p,q,r,t)) := by
  rw [← (fourPairs S).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type]

omit [Fintype S] in
theorem cube_term (W : Matrix S S ℝ) (μ : S → ℝ) (p q r t : S × S) :
    let f := fourPairs S (p,q,r,t)
    (∏ i, μ (f i)) * (∏ e ∈ cube, W (f e.1) (f e.2)) =
      μ p.1 * (μ p.2 * W p.1 p.2) * (μ q.1 * (μ q.2 * W q.1 q.2) *
      (μ r.1 * (μ r.2 * W r.1 r.2) * (μ t.1 * (μ t.2 * W t.1 t.2) *
      ((W p.1 r.2 * W p.2 r.1 * (W q.1 r.2 * W q.2 r.1)) *
       (W p.1 t.2 * W p.2 t.1 * (W q.1 t.2 * W q.2 t.1)))))) := by
  simp [cube,fourPairs,Fin.prod_univ_succ]
  ac_rfl

end Cubic.Rate
