import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.ProperSpace

namespace LOCC.ClosedSuccess

open Set

variable {X P Label : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- Inputs with a feasible parameter that succeeds on every label. -/
def perfectInputs (feasible : Set P) (score : X × P → Label → ℝ) : Set X :=
  { x | ∃ p ∈ feasible, ∀ label, score (x,p) label = 1 }

/-- Eliminating the protocol witness by compact projection preserves
    closedness of the exact-success condition. -/
theorem perfectInputs_closed (feasible : Set P) (compact : IsCompact feasible)
    (score : X × P → Label → ℝ)
    (continuous : ∀ label, Continuous (fun z => score z label)) :
    IsClosed (perfectInputs feasible score) := by
  letI : CompactSpace feasible := isCompact_iff_compactSpace.mp compact
  let lift (z : X × feasible) : X × P := (z.1, z.2.val)
  have lift_continuous : Continuous lift :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let good : Set (X × feasible) := ⋂ label, {z | score (lift z) label = 1}
  have good_closed : IsClosed good :=
    isClosed_iInter fun label => isClosed_eq ((continuous label).comp lift_continuous) continuous_const
  have image_closed := isClosedMap_fst_of_compactSpace good good_closed
  convert image_closed using 1
  ext x
  constructor
  · rintro ⟨p, hp, succeeds⟩
    exact ⟨(x,⟨p,hp⟩), mem_iInter.mpr succeeds, rfl⟩
  · rintro ⟨⟨x',p⟩, succeeds, same⟩
    change x' = x at same
    subst x'
    refine ⟨p.val,p.property,?_⟩
    intro label
    change (x,p) ∈ ⋂ l, {z | score (lift z) l = 1} at succeeds
    have at_label : (x,p) ∈ {z | score (lift z) label = 1} := mem_iInter.mp succeeds label
    exact at_label

/-- With a uniform compact parameter model, a dense success set entails
    exact success everywhere. The witness may depend on the input. -/
theorem perfect_of_dense (feasible : Set P) (compact : IsCompact feasible)
    (score : X × P → Label → ℝ)
    (continuous : ∀ label, Continuous (fun z => score z label))
    (dense_inputs : Set X) (dense : Dense dense_inputs)
    (succeeds : dense_inputs ⊆ perfectInputs feasible score) :
    ∀ x : X, ∃ p ∈ feasible, ∀ label, score (x,p) label = 1 := by
  have closed := perfectInputs_closed feasible compact score continuous
  have all := closure_minimal succeeds closed
  rw [dense.closure_eq] at all
  intro x
  exact all (mem_univ x)

/-- Closed equations on a protocol parameter are a closed constraint. -/
theorem coordinate_equalities_closed {I : Type*} (equations : P → I → ℝ)
    (continuous : ∀ i, Continuous (fun p => equations p i)) (target : I → ℝ) :
    IsClosed {p | ∀ i, equations p i = target i} := by
  have closed := isClosed_iInter (fun i => isClosed_eq (continuous i) (show Continuous (fun _ : P => target i) from continuous_const))
  convert closed using 1
  ext x
  change (∀ i, x ∈ {y | equations y i = target i}) ↔ _
  exact mem_iInter.symm

/-- A closed set of tuples of bounded parameters is compact. This uses
    compact closed balls in each parameter space and applies in particular
    to a finite tree of contractions with any closed feasibility constraints. -/
theorem bounded_parameters_compact {I : Type*} (E : I → Type*)
    [∀ i, PseudoMetricSpace (E i)] [∀ i, ProperSpace (E i)]
    (center : ∀ i, E i) (radius : I → ℝ)
    (constraints : Set (∀ i, E i)) (closed : IsClosed constraints) :
    IsCompact ((Set.univ.pi fun i => Metric.closedBall (center i) (radius i)) ∩ constraints) :=
  (isCompact_univ_pi fun i => isCompact_closedBall (center i) (radius i)).inter_right closed

/-- Concrete parameter template for a bounded measurement tree: a product
    of contraction balls, continuous feasibility equations, and continuous
    per-label objectives. -/
theorem bounded_tree_exact_of_dense {Slot Equation : Type*} (E : Slot → Type*)
    [∀ i, PseudoMetricSpace (E i)] [∀ i, ProperSpace (E i)]
    (center : ∀ i, E i) (radius : Slot → ℝ)
    (equations : (∀ i, E i) → Equation → ℝ) (target : Equation → ℝ)
    (continuous_eq : ∀ j, Continuous (fun p => equations p j))
    (score : X × (∀ i, E i) → Label → ℝ)
    (continuous_score : ∀ label, Continuous (fun z => score z label))
    (dense_inputs : Set X) (dense : Dense dense_inputs)
    (succeeds : ∀ x ∈ dense_inputs, ∃ p : ∀ i, E i,
      (∀ i, p i ∈ Metric.closedBall (center i) (radius i)) ∧
      (∀ j, equations p j = target j) ∧ ∀ label, score (x,p) label = 1) :
    ∀ x : X, ∃ p : ∀ i, E i,
      (∀ i, p i ∈ Metric.closedBall (center i) (radius i)) ∧
      (∀ j, equations p j = target j) ∧ ∀ label, score (x,p) label = 1 := by
  let feasible : Set (∀ i, E i) :=
    (Set.univ.pi fun i => Metric.closedBall (center i) (radius i)) ∩
      {p | ∀ j, equations p j = target j}
  have compact : IsCompact feasible :=
    bounded_parameters_compact E center radius _ (coordinate_equalities_closed equations continuous_eq target)
  have dense_success : dense_inputs ⊆ perfectInputs feasible score := by
    intro x hx
    obtain ⟨p, bounds, equations_hold, all_scores⟩ := succeeds x hx
    exact ⟨p, ⟨fun i _ => bounds i, equations_hold⟩, all_scores⟩
  intro x
  obtain ⟨p, ⟨bounds, equations_hold⟩, all_scores⟩ :=
    perfect_of_dense feasible compact score continuous_score dense_inputs dense dense_success x
  exact ⟨p, fun i => bounds i (mem_univ i), equations_hold, all_scores⟩

#print axioms perfectInputs_closed
#print axioms perfect_of_dense
#print axioms coordinate_equalities_closed
#print axioms bounded_parameters_compact
#print axioms bounded_tree_exact_of_dense

end LOCC.ClosedSuccess
