import Cubic.Rate
import Cubic.Norm

/-!
# Antiferromagnetic biclique maximization for cubic graphs

An element of E is one representative of an undirected edge. E.Simple
excludes loops and duplicate orientations. The type V is the entire
vertex set. The unordered version uses SimpleGraph.edgeFinset directly.
-/
noncomputable section
namespace Cubic
open Finset Stability

/-- The cubic case of the regular Sah--Sawhney--Stoner--Zhao conjecture. -/
theorem biclique_max {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (E : Edges V) (H : Matrix S S ℝ) (he : E.Simple) (h3 : E.CubicGraph)
    (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (Finset.univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    Z E H ^ 6 ≤ Z K33 H ^ Fintype.card V := by
  obtain ⟨_,_,_,hc,_,hm,hf⟩ := normalize hs hn hone
  exact transport_plain he h3 hc hf hm

open scoped Classical in
/-- The full comparison with the same partition function over unordered
edges on both sides. There is no need to supply a vertex numbering. -/
theorem mathlib_bound {V S : Type*} [Fintype V] [Fintype S]
    (G : SimpleGraph V) (h3 : G.IsRegularOfDegree 3)
    (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    graphZ G H (symmetric_entries hs) ^ 6 ≤
      graphZ (completeBipartiteGraph (Fin 3) (Fin 3)) H (symmetric_entries hs) ^ Fintype.card V :=
  simple_adapter G h3 (symmetric_entries hs) fun E he hd => biclique_max E H he hd hs hn hone

/-- Equivalent statement for a Mathlib SimpleGraph and any vertex numbering. -/
theorem simpleGraph_bound {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (label : V ≃ Fin (Fintype.card V))
    (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (Finset.univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    Z (orient G label) H ^ 6 ≤ Z K33 H ^ Fintype.card V :=
  biclique_max _ H (orient_simple G label) (orient_cubic G label h3) hs hn hone

/-- The left product ranges over unordered edges. The benchmark is the
literal sum over assignments to the two classes of size three. -/
theorem unordered_bound {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (h3 : G.IsRegularOfDegree 3)
    (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (Finset.univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    graphZ G H (symmetric_entries hs) ^ 6 ≤
      (∑ f : Fin 3 → S, ∑ g : Fin 3 → S, ∏ i, ∏ j, H (f i) (g j)) ^ Fintype.card V :=
  unordered_adapter G h3 (symmetric_entries hs) fun E he hd => biclique_max E H he hd hs hn hone

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Both improvements for a fixed matrix. Quantification over all vertex
types comes after the choices of the two constants. -/
theorem sharp_bounds (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) (hr : 1 < H.rank) :
    ∃ η δ : ℝ, 0 < η ∧ η < 1 ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Edges V), E.Simple → E.CubicGraph →
      Z E H ≤ η ^ E.triangles.card * Z K33 H ^ ((Fintype.card V : ℝ) / 6) ∧
      Z E H ≤ δ ^ outsideCount E * Z K33 H ^ ((Fintype.card V : ℝ) / 6) ∧
      (Z E H ^ 6 = Z K33 H ^ Fintype.card V ↔ outsideCount E = 0) := by
  obtain ⟨a,c,W,hc,ha,h,hf⟩ := normalize hs hn hone
  exact uniform_bounds (symmetric_entries hs) hn hc ha h hf (nonfactor hr c a)

/-- The exponential factor in the triangle count from Theorem 1.1. -/
theorem triangle_bound (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) (hr : 1 < H.rank) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Edges V),
      E.Simple → E.CubicGraph →
      Z E H ≤ η ^ E.triangles.card * Z K33 H ^ ((Fintype.card V : ℝ) / 6) := by
  obtain ⟨η,_,hη,hl,_,_,h⟩ := sharp_bounds H hs hn hone hr
  exact ⟨η,hη,hl,fun V _ _ E he h3 => (h V E he h3).1⟩

/-- Theorem 1.2. The exponent counts all vertices in components
other than complete bipartite graphs with three vertices per side. -/
theorem stability_bound (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) (hr : 1 < H.rank) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Edges V),
      E.Simple → E.CubicGraph →
      Z E H ≤ δ ^ outsideCount E * Z K33 H ^ ((Fintype.card V : ℝ) / 6) := by
  obtain ⟨_,δ,_,_,hd,hl,h⟩ := sharp_bounds H hs hn hone hr
  exact ⟨δ,hd,hl,fun V _ _ E he h3 => (h V E he h3).2.1⟩

/-- Equality for every rank. The one-positive hypothesis excludes rank zero. -/
theorem equality_iff {V : Type*} [Fintype V] [DecidableEq V] (E : Edges V)
    (H : Matrix S S ℝ) (he : E.Simple) (h3 : E.CubicGraph)
    (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    Z E H ^ 6 = Z K33 H ^ Fintype.card V ↔ H.rank = 1 ∨ outsideCount E = 0 := by
  rcases le_or_gt H.rank 1 with hr | hr
  · obtain ⟨_,hu,_⟩ := real_diagonalization hs
    have hc := hs.rank_eq_card_non_zero_eigs
    have hp := rank_positive hone hc
    exact ⟨fun _ => Or.inl (by omega), fun _ =>
      of_one_nonzero he h3 hu hone (hc.symm.trans_le hr)⟩
  · obtain ⟨_,_,_,_,_,_,h⟩ := sharp_bounds H hs hn hone hr
    simpa only [hr.ne',false_or] using (h V E he h3).2.2

/-- Theorem 1.3. The normalization in the paper is attained and the
normalized benchmark distinguishes the rank-one case. -/
theorem kappa_bounds (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    0 < cubicScale H ∧ IsGreatest (scaleValues H) (cubicScale H) ∧
      1 ≤ kappa H ∧ kappa H ≤ 16 ∧ (kappa H = 1 ↔ H.rank = 1) := by
  obtain ⟨_,hu,hd⟩ := real_diagonalization hs
  exact calibration (transpose_real hs) hn hu hd hone hs.rank_eq_card_non_zero_eigs

/-- The explicit loss per vertex in Theorem 1.3. The right side
also works when the rank is one, with factor one. -/
theorem quantitative_bound {V : Type*} [Fintype V] [DecidableEq V] (E : Edges V)
    (H : Matrix S S ℝ) (he : E.Simple) (h3 : E.CubicGraph)
    (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    Z E H ≤ (kappa H ^ (-1 / 2 ^ 30 : ℝ)) ^ outsideCount E *
      Z K33 H ^ ((Fintype.card V : ℝ) / 6) := by
  obtain ⟨_,hu,hd⟩ := real_diagonalization hs
  exact quantitative_of_diagonal he h3 (transpose_real hs) hn hu hd hone

/-- Applying a proposed stability bound just to the cube forces this
lower bound on the factor, in particular for any uniform choice. -/
theorem rate_converse (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1)
    (δ : ℝ) (hd : 0 ≤ δ)
    (hb : Z Rate.cube H ≤ δ ^ 8 * Z K33 H ^ (8 / 6 : ℝ)) :
    kappa H ^ (-7 / 48 : ℝ) ≤ δ := by
  obtain ⟨_,_,_,hc,ha,h,hf⟩ := normalize hs hn hone
  apply Rate.converse h hc ha hn hf hd
  simpa only [Rate.cube_outside,Fintype.card_fin,Nat.cast_ofNat] using hb

end Cubic
