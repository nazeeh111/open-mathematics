import Cubic
import Examples
import Cubic.Irregular

/-!
A consumer check with raw assignment sums on both sides. The first
test avoids all project definitions for edges, degree, admissibility,
and the partition function. The second uses Mathlib's unordered edges.
-/
open Finset

theorem cubic_check {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (E : Finset (V × V)) (H : Matrix S S ℝ)
    (he : ∀ e ∈ E, e.1 ≠ e.2 ∧ (e.2,e.1) ∉ E)
    (hd : ∀ v, (E.filter fun e => e.1 = v ∨ e.2 = v).card = 3)
    (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    (∑ f : V → S, ∏ e ∈ E, H (f e.1) (f e.2)) ^ 6 ≤
      (∑ f : Fin 3 → S, ∑ g : Fin 3 → S, ∏ i, ∏ j, H (f i) (g j)) ^ Fintype.card V := by
  have h := Cubic.biclique_max E H he hd hs hn hone
  rw [Cubic.Z_K33, Cubic.bic_expand] at h
  simpa only [Cubic.Z, Cubic.part, prod_const_one, one_mul] using h

theorem unordered_check {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 3)
    (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    (∑ f : V → S, ∏ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v => H (f u) (f v),fun u v => Cubic.symmetric_entries hs (f u) (f v)⟩ e) ^ 6 ≤
      (∑ f : Fin 3 → S, ∑ g : Fin 3 → S, ∏ i, ∏ j, H (f i) (g j)) ^ Fintype.card V :=
  Cubic.unordered_bound G hd H hs hn hone

open scoped Classical in
/-- A consumer with neither an edge orientation nor explicit decidability data. -/
theorem mathlib_check {V S : Type*} [Fintype V] [Fintype S]
    (G : SimpleGraph V) (hd : G.IsRegularOfDegree 3)
    (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    Cubic.graphZ G H (Cubic.symmetric_entries hs) ^ 6 ≤
      Cubic.graphZ (completeBipartiteGraph (Fin 3) (Fin 3)) H (Cubic.symmetric_entries hs) ^
        Fintype.card V :=
  Cubic.mathlib_bound G hd H hs hn hone

/-- Each constant is chosen before the vertex type and the graph. -/
theorem triangle_check {S : Type*} [Fintype S] [DecidableEq S]
    (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) (hr : 1 < H.rank) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Cubic.Edges V),
        E.Simple → E.CubicGraph →
        Cubic.Z E H ≤ η ^ E.triangles.card * Cubic.Z Cubic.K33 H ^ ((Fintype.card V : ℝ) / 6) :=
  Cubic.triangle_bound H hs hn hone hr

theorem stability_check {S : Type*} [Fintype S] [DecidableEq S]
    (H : Matrix S S ℝ) (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) (hr : 1 < H.rank) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Cubic.Edges V),
        E.Simple → E.CubicGraph →
        Cubic.Z E H ≤ δ ^ Cubic.Stability.outsideCount E *
          Cubic.Z Cubic.K33 H ^ ((Fintype.card V : ℝ) / 6) :=
  Cubic.stability_bound H hs hn hone hr

theorem equality_check {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (E : Cubic.Edges V) (H : Matrix S S ℝ) (he : E.Simple) (hd : E.CubicGraph)
    (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    Cubic.Z E H ^ 6 = Cubic.Z Cubic.K33 H ^ Fintype.card V ↔
      H.rank = 1 ∨ Cubic.Stability.outsideCount E = 0 :=
  Cubic.equality_iff E H he hd hs hn hone

/-- Numerical expressions and the explicit constant from (3.1) and (3.5). -/
theorem wheel_check {S : Type*} [Fintype S] [DecidableEq S]
    {W : Matrix S S ℝ} {μ : S → ℝ} (h : Cubic.Normal W μ) :
    let s := ∑ i, μ i * ∑ j, μ j *
      (∑ k, μ k * Cubic.centered W i k * Cubic.centered W j k) ^ 2
    let C := 1 + 22 / (3 * Real.sqrt 3)
    (1 + 3 * s) ^ 2 ≤ Cubic.K W μ ∧ C < 16 / 3 ∧
      (∑ x, μ x * Cubic.wheel W μ x) ≤ 1 + C * s ∧
      1 + C * s ≤ Cubic.K W μ ^ (8 / 9 : ℝ) ∧
      Cubic.paperEta W μ = max (Cubic.K W μ ^ (-1 / 6 : ℝ))
        ((1 + C * s) ^ (1 / 4 : ℝ) / Cubic.K W μ ^ (2 / 9 : ℝ)) :=
  ⟨Cubic.K_lower h,Cubic.Spec.coefficient_lt,Cubic.wheel_upper_exact h,Cubic.envelope_power h,rfl⟩

theorem induction_check {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {W : Matrix S S ℝ} {μ : S → ℝ} {E : Cubic.Edges V} {m : V → S → ℝ}
    (h : Cubic.Normal W μ) (he : E.Simple) (hd : ∀ v, E.deg v ≤ 3)
    (hm : ∀ v i, 0 ≤ m v i) (ht : ∀ v, E.Tri v → E.deg v = 3 ∧ m v = μ) :
    Cubic.part E W m ≤ Cubic.paperEta W μ ^ E.triangles.card *
      Cubic.bound (Cubic.cost W) E m :=
  Cubic.paper_admissible h ⟨he,hd,hm,ht⟩

/-- Quantitative statements with the variational set and both exponents fixed. -/
theorem rate_check {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (E : Cubic.Edges V) (H : Matrix S S ℝ) (he : E.Simple) (hd : E.CubicGraph)
    (hs : H.IsHermitian) (hn : ∀ i j, 0 ≤ H i j)
    (hone : (univ.filter fun i => 0 < hs.eigenvalues i).card = 1) :
    let values : Set ℝ := {r | ∃ x : S → ℝ, (∀ i, 0 ≤ x i) ∧
      (∑ i, x i ^ (3 / 2 : ℝ)) = 1 ∧ r = ∑ i, x i * ∑ j, H i j * x j}
    let c := sSup values
    let κ := Cubic.Z Cubic.K33 H / c ^ 9
    0 < c ∧ IsGreatest values c ∧ 1 ≤ κ ∧ κ ≤ 16 ∧ (κ = 1 ↔ H.rank = 1) ∧
    Cubic.Z E H ≤ (κ ^ (-1 / 2 ^ 30 : ℝ)) ^ Cubic.Stability.outsideCount E *
      Cubic.Z Cubic.K33 H ^ ((Fintype.card V : ℝ) / 6) ∧
    (∀ δ : ℝ, 0 ≤ δ → Cubic.Z Cubic.Rate.cube H ≤ δ ^ 8 * Cubic.Z Cubic.K33 H ^ (8 / 6 : ℝ) →
      κ ^ (-7 / 48 : ℝ) ≤ δ) := by
  obtain ⟨hc,hc',hh,hu,hr⟩ := Cubic.kappa_bounds H hs hn hone
  exact ⟨hc,hc',hh,hu,hr,Cubic.quantitative_bound E H he hd hs hn hone,
    Cubic.rate_converse H hs hn hone⟩

open Cubic Cubic.Irregular in
/-- The degree-dependent inequality reverses on the actual six-spin input. -/
theorem irregular_check :
    G.Simple ∧ (∀ v, G.deg v = ![2,3,4,1,1,1] v) ∧
    (∀ i j, 0 < M i j) ∧ M.IsHermitian ∧
    (univ.filter fun i => 0 < hermitian.eigenvalues i).card = 1 ∧
    (univ.filter fun i => hermitian.eigenvalues i < 0).card = 2 ∧
    (univ.filter fun i => hermitian.eigenvalues i = 0).card = 3 ∧
    (∏ e ∈ G, Z (bip (G.deg e.1) (G.deg e.2)) M ^ (1 / ((G.deg e.1 : ℝ) * G.deg e.2))) <
      Z G M ∧
    2008 ≤ 2 ^ 135 * (Z G M ^ 24 / comparison - 1) ∧
      2 ^ 135 * (Z G M ^ 24 / comparison - 1) < 2009 :=
  ⟨valid.1,valid.2.2.1,positive,hermitian,inertia.1,inertia.2.1,inertia.2.2,real_reversal,excess.2⟩

open Cubic Cubic.Irregular in
/-- The very same six-spin interaction gives strict inequality in
the other direction on the cubic example. -/
theorem same_matrix_check :
    realProduct < Z G M ∧ Z Rate.cube M ^ 6 < Z K33 M ^ 8 := by
  obtain ⟨he,h3,_⟩ := Rate.cube_valid
  have hn (i j) := (positive i j).le
  have hb := biclique_max _ M he h3 hermitian hn inertia.1
  have hi := equality_iff _ M he h3 hermitian hn inertia.1
  rw [rank_three,Rate.cube_outside,Fintype.card_fin] at hi
  rw [Fintype.card_fin] at hb
  exact ⟨real_reversal,hb.lt_of_ne (fun h => (by decide : ¬ ((3 : ℕ) = 1 ∨ (8 : ℕ) = 0)) (hi.mp h))⟩

/-- The empty graph includes its single empty assignment for every spin type. -/
theorem empty_check {S : Type*} [Fintype S] (H : Matrix S S ℝ) :
    Cubic.Z (∅ : Cubic.Edges (Fin 0)) H = 1 := by
  simp [Cubic.Z,Cubic.part]

open Cubic Cubic.Irregular in
/-- This is the signed model, with its original degree-dependent laws. -/
theorem mechanism_check :
    M = (2 : ℝ) ^ 17 • signedModel weights (dots vectors) (1/2) ∧
    (∀ d, (∑ i, spinLaw d i) = 1 ∧ (∀ i, 0 < spinLaw d i) ∧ Centred (dots vectors) (spinLaw d)) ∧
    (∀ t : ℝ, Z G (signedModel weights (dots vectors) t) /
      (normalizer 1 ^ 3 * normalizer 2 * normalizer 3 * normalizer 4) =
      1 - t ^ 3 * Matrix.trace (sigmaAt 2 * sigmaAt 3 * sigmaAt 4)) ∧
    Matrix.trace (sigmaAt 2 * sigmaAt 3 * sigmaAt 4) < 0 ∧
    (∀ d, 0 ≤ Matrix.trace (sigmaAt d ^ 3)) :=
  ⟨scaled_input,fun d => ⟨law_sum d,law_pos d,law_center d⟩,normalized_graph,sign_change⟩

-- Replay.lean additionally checks the axiom dependencies of every theorem.
#print axioms Cubic.biclique_max
#print axioms Cubic.mathlib_bound
#print axioms Cubic.quantitative_bound
#print axioms Cubic.rate_converse
#print axioms Cubic.equality_iff
#print axioms cubic_check
#print axioms mathlib_check
#print axioms rate_check
#print axioms irregular_check
#print axioms mechanism_check
#print axioms same_matrix_check
#print axioms empty_check
