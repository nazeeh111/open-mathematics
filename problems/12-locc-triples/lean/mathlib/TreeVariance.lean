import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators InnerProductSpace

namespace LOCC.TreeVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conditional variance identity at a finite split. -/
theorem finiteSplitVariance {ι : Type*} (children : Finset ι)
    (w : ι → ℝ) (y : ι → E) (x : E)
    (weight_sum : ∑ i ∈ children, w i = 1)
    (barycenter : ∑ i ∈ children, w i • y i = x) :
    ∑ i ∈ children, w i * ‖y i - x‖^2 =
      (∑ i ∈ children, w i * ‖y i‖^2) - ‖x‖^2 := by
  have inner_mean : ∑ i ∈ children, w i * ⟪y i, x⟫_ℝ = ‖x‖^2 := by
    calc
      _ = ⟪(∑ i ∈ children, w i • y i), x⟫_ℝ := by
        rw [sum_inner]
        simp_rw [real_inner_smul_left]
      _ = _ := by rw [barycenter, real_inner_self_eq_norm_sq]
  calc
    _ = ∑ i ∈ children,
        (w i * ‖y i‖^2 - 2 * (w i * ⟪y i, x⟫_ℝ) + w i * ‖x‖^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_sq_real]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        inner_mean, ← Finset.sum_mul, weight_sum]
      ring

/-- Finite martingale tree with arbitrary finite branching. -/
inductive SplitTree (E : Type*) where
  | leaf (value : E)
  | split (value : E) (n : Nat) (weights : Fin n → ℝ) (children : Fin n → SplitTree E)

namespace SplitTree

def value : SplitTree E → E
  | .leaf x => x
  | .split x _ _ _ => x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem split_value (x : E) (n : Nat) (w : Fin n → ℝ) (children : Fin n → SplitTree E) :
    (SplitTree.split x n w children).value = x := rfl

def IsMartingale : SplitTree E → Prop
  | .leaf _ => True
  | .split x _ w children =>
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∑ i, w i • (children i).value = x) ∧ ∀ i, IsMartingale (children i)

/-- Conditional expectation of the squared norm at a terminal node. -/
def terminalEnergy : SplitTree E → ℝ
  | .leaf x => ‖x‖^2
  | .split _ _ w children => ∑ i, w i * terminalEnergy (children i)

/-- Conditional expectation of the sum of squared increments to termination. -/
def variation : SplitTree E → ℝ
  | .leaf _ => 0
  | .split x _ w children =>
    ∑ i, w i * (‖(children i).value - x‖^2 + variation (children i))

theorem telescope (tree : SplitTree E) (martingale : tree.IsMartingale) :
    tree.variation = tree.terminalEnergy - ‖tree.value‖^2 := by
  induction tree with
  | leaf x => simp [variation, terminalEnergy, value]
  | split x n w children ih =>
      obtain ⟨_, total, mean, children_martingale⟩ := martingale
      have local_step := finiteSplitVariance Finset.univ w (fun i => (children i).value)
        x total mean
      simp only [variation, terminalEnergy, split_value]
      simp_rw [fun i => ih i (children_martingale i), mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [local_step]
      ring

/-- A pointwise bound on all terminal squared norms is preserved by
    conditional expectation on the tree. -/
def TerminalBound (limit : ℝ) : SplitTree E → Prop
  | .leaf x => ‖x‖^2 ≤ limit
  | .split _ _ _ children => ∀ i, TerminalBound limit (children i)

theorem terminalEnergy_le (tree : SplitTree E) (limit : ℝ)
    (martingale : tree.IsMartingale) (bound : tree.TerminalBound limit) :
    tree.terminalEnergy ≤ limit := by
  induction tree with
  | leaf x => exact bound
  | split x n w children ih =>
    obtain ⟨nonnegative, total, _, children_martingale⟩ := martingale
    calc
      _ ≤ ∑ i, w i * limit := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (ih i (children_martingale i) (bound i))
          (nonnegative i))
      _ = limit := by rw [← Finset.sum_mul, total, one_mul]

/-- A stopping decision may truncate any node or retain its full split
    and decide separately at every child. -/
inductive Prefix : SplitTree E → SplitTree E → Prop
  | stop (tree : SplitTree E) : Prefix (.leaf tree.value) tree
  | keep {x : E} {n : Nat} {w : Fin n → ℝ} {children stopped : Fin n → SplitTree E} :
      (∀ i, Prefix (stopped i) (children i)) →
        Prefix (.split x n w stopped) (.split x n w children)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem Prefix.sameValue {stopped original : SplitTree E} (h : Prefix stopped original) :
    stopped.value = original.value := by
  cases h <;> rfl

theorem Prefix.martingale {stopped original : SplitTree E} (h : Prefix stopped original)
    (martingale : original.IsMartingale) : stopped.IsMartingale := by
  induction h with
  | stop => trivial
  | keep prefixes ih =>
    obtain ⟨weights, total, mean, children_martingale⟩ := martingale
    refine ⟨weights, total, ?_, fun i => ih i (children_martingale i)⟩
    simpa only [fun i => (prefixes i).sameValue] using mean

theorem stoppedTelescope {stopped original : SplitTree E} (h : Prefix stopped original)
    (martingale : original.IsMartingale) :
    stopped.variation = stopped.terminalEnergy - ‖original.value‖^2 := by
  rw [← h.sameValue]
  exact telescope stopped (h.martingale martingale)

theorem stoppedVariation_le {stopped original : SplitTree E} (h : Prefix stopped original)
    (martingale : original.IsMartingale) (limit : ℝ) (bound : stopped.TerminalBound limit) :
    stopped.variation ≤ limit - ‖original.value‖^2 := by
  rw [stoppedTelescope h martingale]
  exact sub_le_sub_right (terminalEnergy_le stopped limit (h.martingale martingale) bound) _

/-- Reuse the split probabilities while reading another vector-valued
    state from every node. -/
def mapValues {X : Type*} (f : X → E) : SplitTree X → SplitTree E
  | .leaf x => .leaf (f x)
  | .split x n w children => .split (f x) n w (fun i => mapValues f (children i))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem mapValues_value {X : Type*} (f : X → E) (tree : SplitTree X) :
    (mapValues f tree).value = f tree.value := by
  cases tree <;> rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A local comparison of squared increments, with nonnegative edge weights. -/
def EdgeComparison {X : Type*} (f : X → E) (g : X → F) (factor : ℝ) :
    SplitTree X → Prop
  | .leaf _ => True
  | .split x _ w children => ∀ i, 0 ≤ w i ∧
    ‖f (children i).value - f x‖^2 ≤ factor * ‖g (children i).value - g x‖^2 ∧
      EdgeComparison f g factor (children i)

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem variation_le_of_edgeComparison {X : Type*}
    (f : X → E) (g : X → F) (factor : ℝ) (tree : SplitTree X)
    (comparison : EdgeComparison f g factor tree) :
    (mapValues f tree).variation ≤ factor * (mapValues g tree).variation := by
  induction tree with
  | leaf x => simp [mapValues, variation]
  | split x n w children ih =>
    simp only [mapValues, variation, mapValues_value, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨weight, increment, child⟩ := comparison i
    rw [mul_left_comm factor (w i)]
    simpa only [mul_add, mul_assoc] using
      mul_le_mul_of_nonneg_left (add_le_add increment (ih i child)) weight

end SplitTree

#print axioms finiteSplitVariance
#print axioms SplitTree.telescope
#print axioms SplitTree.stoppedTelescope
#print axioms SplitTree.stoppedVariation_le
#print axioms SplitTree.variation_le_of_edgeComparison

end LOCC.TreeVariance
