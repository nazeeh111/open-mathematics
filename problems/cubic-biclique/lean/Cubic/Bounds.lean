import Cubic.Diagonal
import Cubic.Stability

/-! Simultaneous bounds, with both constants uniform over all finite
simple cubic graphs. The whole calculation before the spectral theorem
can be checked directly from a supplied diagonalization. -/
noncomputable section
namespace Cubic
open Stability Finset
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {H W : Matrix S S ℝ} {a : S → ℝ} {c : ℝ}

theorem uniform_bounds (hs : ∀ i j, H i j = H j i) (hn : ∀ i j, 0 ≤ H i j)
    (hc : 0 < c) (ha : ∀ i, 0 ≤ a i) (h : Normal W (fun i => a i ^ 3))
    (hf : ∀ i j, H i j = c * a i * a j * W i j)
    (hr : ¬ ∀ i j, H i j = c * a i * a j) :
    ∃ η δ : ℝ, 0 < η ∧ η < 1 ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Edges V), E.Simple → E.CubicGraph →
      Z E H ≤ η ^ E.triangles.card * Z K33 H ^ ((Fintype.card V : ℝ) / 6) ∧
      Z E H ≤ δ ^ outsideCount E * Z K33 H ^ ((Fintype.card V : ℝ) / 6) ∧
      (Z E H ^ 6 = Z K33 H ^ Fintype.card V ↔ outsideCount E = 0) := by
  have hv := varies_of_nonfactor ha hf hr
  obtain ⟨b,hb,hl,hw⟩ := wheel_exponent h hv
  have hp := eta_pos (zero_lt_one.trans_le (one_le_K h)) b
  obtain ⟨hd,hd'⟩ := rate_range h hv hl
  refine ⟨_,_,hp,hl,hd,hd',?_⟩
  intro U _ _ E he h3
  have hz := original_stability h hc hf hv hb hl hw he h3
  have hk := benchmark_pos h hc hf
  exact ⟨counting_discount hn hc hf h hb hw he h3,
    root_six (Z_nonneg _ hn) hk.le (pow_nonneg hd.le _) hz,
    equality_criterion he hs hd hd' hk hz⟩

omit [DecidableEq S] in
theorem unordered_adapter (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (h3 : G.IsRegularOfDegree 3) (hs : ∀ i j, H i j = H j i)
    (hb : ∀ E : Edges V, E.Simple → E.CubicGraph → Z E H ^ 6 ≤ Z K33 H ^ Fintype.card V) :
    graphZ G H hs ^ 6 ≤
      (∑ f : Fin 3 → S, ∑ g : Fin 3 → S, ∏ i, ∏ j, H (f i) (g j)) ^ Fintype.card V := by
  let l := Fintype.equivFin V
  have q := hb _ (orient_simple G l) (orient_cubic G l h3)
  rw [graphZ_eq hs (orient_simple G l) (orient_adj G l), Z_K33, bic_expand] at q
  simpa only [prod_const_one,one_mul] using q

end Cubic
