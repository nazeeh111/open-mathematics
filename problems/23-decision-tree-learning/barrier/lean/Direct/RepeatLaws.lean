import Direct.RepeatFlowProjection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sampling subsets and balancing the mass on each slice
-/

open Finset
noncomputable section
namespace Direct.Repetition.Lists

open scoped Classical

variable {I : Type} [DecidableEq I]

/-- A uniform random subset. -/
def fair (s x : Finset I) : ℝ :=
  if x ⊆ s then 1 / (2 : ℝ)^s.card else 0

/-- Retain each element with probability 3/4. -/
def keep (s y : Finset I) : ℝ :=
  if y ⊆ s then (3 : ℝ)^y.card / 4^s.card else 0

/-- Retain each element with probability 2/3. -/
def thin (y x : Finset I) : ℝ :=
  if x ⊆ y then (2 : ℝ)^x.card / 3^y.card else 0

/-- Include x and add each other member of s with probability 1/2. -/
def fill (s x y : Finset I) : ℝ :=
  if x ⊆ y ∧ y ⊆ s then (2 : ℝ)^x.card / 2^s.card else 0

-- Reduce the degenerate experiment here. The defining equations then
-- belong to this module and are shared by the different importing proofs.
private theorem empty_experiment :
    fair (∅ : Finset I) ∅ = 1 ∧ keep (∅ : Finset I) ∅ = 1 ∧
    fill (∅ : Finset I) ∅ ∅ = 1 := by
  simp [fair, keep, fill]

variable [Fintype I]

def avg (s : Finset I) (p : Finset I → ℝ) : ℝ := ∑ x, fair s x * p x
def above (s x : Finset I) (g : Finset I → ℝ) : ℝ := ∑ y, fill s x y * g y
def code (p : Finset I → ℝ) (y : Finset I) : ℝ := ∑ x, thin y x * p x
def invMean (s : Finset I) (g : Finset I → ℝ) : ℝ :=
  ∑ x, fair s x * (above s x g)⁻¹

/-- The balanced marginal of the slice indexed by y. -/
def load (w : Finset I → ℝ) (y : Finset I) : Finset I → ℝ :=
  let source := fun s => w s * keep s y
  if h : ∀ s, 0 ≤ source s then Flow.marginal (Flow.exists_balanced h).choose
  else fun _ => 0

/-- One unit of mass per index, keeping repeated sets separate. -/
def hist {A : Type} (U : Finset A) (S : A → Finset I) (s : Finset I) : ℝ :=
  ∑ a ∈ U, if S a = s then (1 : ℝ) else 0

private theorem above_zero (s x : Finset I) : above s x (fun _ => 0) = 0 := by
  simp [above]

omit [Fintype I] in
private theorem hist_empty {A : Type} (S : A → Finset I) (s : Finset I) :
    hist ∅ S s = 0 := by
  simp [hist]

/-- The three probability laws and the joint law of the two nested subsets. -/
structure Laws (I : Type) [DecidableEq I] [Fintype I] : Prop where
  fair_nonneg : ∀ s x : Finset I, 0 ≤ fair s x
  fair_pos : ∀ s x : Finset I, 0 < fair s x ↔ x ⊆ s
  fair_sum : ∀ s : Finset I, ∑ x, fair s x = 1
  keep_nonneg : ∀ s y : Finset I, 0 ≤ keep s y
  keep_pos : ∀ s y : Finset I, 0 < keep s y ↔ y ⊆ s
  keep_sum : ∀ s : Finset I, ∑ y, keep s y = 1
  thin_nonneg : ∀ y x : Finset I, 0 ≤ thin y x
  thin_sum : ∀ y : Finset I, ∑ x, thin y x = 1
  fill_nonneg : ∀ s x y : Finset I, 0 ≤ fill s x y
  joint : ∀ s x y : Finset I, fair s x * fill s x y = keep s y * thin y x
  above_pos : ∀ s x : Finset I, x ⊆ s → ∀ g : Finset I → ℝ,
    (∀ y, y ⊆ s → 0 < g y) → 0 < above s x g
  keep_insert : ∀ s : Finset I, ∀ i : I, i ∉ s → ∀ g : Finset I → ℝ,
    (∑ y, keep (insert i s) y * g y) =
      ((∑ y, keep s y * g y) + 3 * ∑ y, keep s y * g (insert i y)) / 4
  fair_insert : ∀ s : Finset I, ∀ i : I, i ∉ s → ∀ g : Finset I → ℝ,
    (∑ y, fair (insert i s) y * g y) =
      ((∑ y, fair s y * g y) + ∑ y, fair s y * g (insert i y)) / 2
  fill_lo : ∀ s x : Finset I, x ⊆ s → ∀ i : I, i ∉ s → ∀ g : Finset I → ℝ,
    above (insert i s) x g =
      (above s x g + above s x (fun y => g (insert i y))) / 2
  fill_hi : ∀ s x : Finset I, x ⊆ s → ∀ i : I, i ∉ s → ∀ g : Finset I → ℝ,
    above (insert i s) (insert i x) g = above s x (fun y => g (insert i y))

/-- A growth requirement only on the relevant subcube. -/
structure Regular {I : Type} [DecidableEq I] (s : Finset I) (g : Finset I → ℝ) : Prop where
  pos : ∀ y, y ⊆ s → 0 < g y
  ratio : ∀ y, y ⊆ s → ∀ i, i ∈ s → i ∉ y → g y ≤ 2 * g (insert i y)

variable (I : Type) [DecidableEq I] [Fintype I]

/-- Slice properties of a nonnegative vector of source weights. -/
structure Slices : Prop where
  balanced : ∀ (w : Finset I → ℝ), (∀ s, 0 ≤ w s) → ∀ y,
    ∃ f, Flow.Balanced (fun s => w s * keep s y) f ∧ Flow.marginal f = load w y
  nonneg : ∀ (w : Finset I → ℝ), (∀ s, 0 ≤ w s) → ∀ y u, 0 ≤ load w y u
  pos : ∀ (w : Finset I → ℝ), (∀ s, 0 ≤ w s) → ∀ s, 0 < w s →
    ∀ y u, y ⊆ s → u ⊆ s → 0 < load w y u
  total : ∀ (w : Finset I → ℝ), (∀ s, 0 ≤ w s) → (∑ y, ∑ u, load w y u) = ∑ s, w s
  decrease : ∀ (w : Finset I → ℝ), (∀ s, 0 ≤ w s) → ∀ y, Antitone (load w y)
  upper : ∀ (w : Finset I → ℝ), (∀ s, 0 ≤ w s) → ∀ y i, i ∉ y →
    ∀ s, load w (insert i y) s ≤ 3 * load w y s
  regular : ∀ (w z : Finset I → ℝ), (∀ s, 0 ≤ w s) → (∀ s, 0 ≤ z s) →
    ∀ s, 0 < w s → 0 < z s → Regular s (fun y => load w y s / load z y s)
  ratio_sum : ∀ (w z : Finset I → ℝ), (∀ s, 0 ≤ w s) → (∀ s, 0 ≤ z s) →
    ∀ y, (∑ s, z s * keep s y * (load w y s / load z y s)) ≤ ∑ u, load w y u

end Direct.Repetition.Lists
