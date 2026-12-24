import Cubic.SpecTilt
import Cubic.Graph

/-!
A complete component with a common measure separates by conditioning on one
vertex at a time. Only the estimate for a component of size four uses positivity.
-/

noncomputable section
namespace Cubic.Spec

open Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
  {E : Edges V} {W : Matrix S S ℝ} {μ : S → ℝ}

/-- The complete graph partition function by first-vertex conditioning. -/
noncomputable def clique (W : Matrix S S ℝ) : ℕ → (S → ℝ) → ℝ :=
  Nat.rec (motive := fun _ => (S → ℝ) → ℝ) (fun _ => 1)
    (fun _ Z p => ∑ i, p i * Z (tilt W p i))

lemma clique_zero (W : Matrix S S ℝ) (p : S → ℝ) : clique W 0 p = 1 := rfl

lemma clique_succ (W : Matrix S S ℝ) (n : ℕ) (p : S → ℝ) :
    clique W (n+1) p = ∑ i, p i * clique W n (tilt W p i) := rfl

lemma clique_three (W : Matrix S S ℝ) (p : S → ℝ) :
    clique W 3 p = ∑ i, p i * ∑ j, p j * ∑ k, p k * W i j * W i k * W j k := by
  simp only [clique_succ, clique_zero, tilt, mul_one]
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  ring

lemma clique_four [DecidableEq S] (h : Normal W μ) : clique W 4 μ ≤ 1 := by
  rw [clique_succ]
  calc
    _ ≤ ∑ i, μ i * 1 := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (h.mass i)
      rw [clique_three]
      exact triangle_upper h (tilt_nonneg h.nonneg h.mass i) (h.row i)
    _ = 1 := by simpa only [mul_one] using h.prob

omit [Fintype V] in
private lemma simple_drop (he : E.Simple) (u : V) : (E.drop u).Simple := by
  intro e h
  have ht := he e (mem_filter.mp h).1
  exact ⟨ht.1, fun h' => ht.2 (mem_filter.mp h').1⟩

omit [Fintype V] in
private lemma drop_adj (E : Edges V) (u v w : V) :
    (E.drop u).Adj v w ↔ E.Adj v w ∧ v ≠ u ∧ w ≠ u := by
  simp only [Edges.drop, Edges.Adj, mem_filter]
  tauto

omit [Fintype V] in
private lemma clique_drop {u : V} {D : Finset V} (hu : u ∉ D)
    (hd : ∀ v ∈ insert u D, ∀ w, E.Adj v w ↔ w ∈ insert u D ∧ v ≠ w) :
    ∀ v ∈ D, ∀ w, (E.drop u).Adj v w ↔ w ∈ D ∧ v ≠ w := by
  intro v hv w
  rw [drop_adj, hd v (mem_insert_of_mem hv), mem_insert]
  constructor
  · rintro ⟨⟨hw, hvw⟩, _, hwu⟩
    exact ⟨hw.resolve_left hwu, hvw⟩
  · rintro ⟨hw, hvw⟩
    exact ⟨⟨Or.inr hw, hvw⟩, fun h => hu (h ▸ hv), fun h => hu (h ▸ hw)⟩

omit [Fintype V] in
private lemma filter_drop (E : Edges V) (u : V) (D : Finset V) :
    (E.drop u).filter (fun e => e.1 ∉ D ∧ e.2 ∉ D) =
      E.filter (fun e => e.1 ∉ insert u D ∧ e.2 ∉ insert u D) := by
  ext e
  simp only [Edges.drop, mem_filter, mem_insert, not_or]
  tauto

omit [Fintype V] [Fintype S] in
private lemma restore_measure {u : V} {D : Finset V}
    (hd : ∀ v ∈ insert u D, ∀ w, E.Adj v w ↔ w ∈ insert u D ∧ v ≠ w)
    (m : V → S → ℝ) (x : S) :
    (fun v => if v ∈ D then μ else after E W μ m u x v) =
      (fun v => if v ∈ insert u D then μ else m v) := by
  funext v
  by_cases hv : v ∈ D
  · simp [hv]
  by_cases hvu : v = u
  · subst v
    simp [after]
  · have hna : ¬ E.Adj u v := by rw [hd u (mem_insert_self _ _), mem_insert]; tauto
    simp [hv, hvu, after, hna]

/-- Separating a complete component replaces the measure at each removed vertex
by the fixed probability measure used in the conditioning rule. -/
lemma clique_component
    (step : ∀ {F : Edges V}, F.Simple → ∀ (n : V → S → ℝ) (v : V),
      part F W n = ∑ x, n v x * part (F.drop v) W (after F W μ n v x))
    (he : E.Simple) (m : V → S → ℝ) (p : S → ℝ) (D : Finset V)
    (hd : ∀ u ∈ D, ∀ v, E.Adj u v ↔ v ∈ D ∧ u ≠ v)
    (hu : ∀ u ∈ D, m u = p) :
    part E W m = clique W D.card p *
      part (E.filter (fun e => e.1 ∉ D ∧ e.2 ∉ D)) W
        (fun v => if v ∈ D then μ else m v) := by
  induction D using Finset.induction_on generalizing E m p with
  | empty => simp [clique_zero]
  | @insert u D hnot ih =>
    rw [step he m u, card_insert_of_not_mem hnot, clique_succ, sum_mul]
    apply sum_congr rfl
    intro x _
    have hm : ∀ v ∈ D, after E W μ m u x v = tilt W p x := by
      intro v hv
      have hn : v ≠ u := fun h => hnot (h ▸ hv)
      have ha : E.Adj u v :=
        (hd u (mem_insert_self _ _) v).mpr ⟨mem_insert_of_mem hv, Ne.symm hn⟩
      rw [after, if_neg hn, if_pos ha, hu v (mem_insert_of_mem hv)]
    rw [ih (simple_drop he u) _ (tilt W p x) (clique_drop hnot hd) hm,
      filter_drop, restore_measure hd m x, hu u (mem_insert_self _ _), mul_assoc]

end Cubic.Spec
