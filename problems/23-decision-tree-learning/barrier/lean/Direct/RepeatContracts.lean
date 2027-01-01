import Direct.RepeatLaw

/-!
# Statements used to assemble the finite list count

These proposition-valued interfaces separate the subset identities, the
one-coordinate inequality, and the cost calculation. Their proofs can be
checked independently. The final list theorem instantiates all of them.
-/

open Finset Real
noncomputable section
namespace Direct.Repetition.Lists

/-- The one-coordinate inequality with arbitrary positive comparison means. -/
def CoinBound : Prop :=
  ∀ a b A B : ℝ, 0 < a → 0 < b → a ≤ 2*b → 0 < A → 0 < B →
    1 / (a+b) + 1 / (2*b) ≤
      exp ((log A + 3 * log B) / 4) * ((a⁻¹ / A + 3 * (b⁻¹ / B)) / 4)

variable (I : Type) [DecidableEq I] [Fintype I]

def InverseBound : Prop :=
  ∀ (s : Finset I) (g : Finset I → ℝ), Regular s g → invMean s g ≤ exp (-losses s g)

def RowBound : Prop :=
  ∀ (s : Finset I) (p g : Finset I → ℝ), (∀ x, 0 ≤ p x) → (∀ x, p x ≤ 1) →
    Regular s g → 0 < avg s p →
    2 * log (avg s p) + losses s g ≤ (∑ y, keep s y * (code p y * g y)) - 1

/-- Comparison with any decreasing array of the same total mass. -/
def CompareBound : Prop :=
  ∀ (w : Finset I → ℝ), (∀ s, 0 ≤ w s) → ∀ q : Finset I → Finset I → ℝ,
    (∀ y u, 0 ≤ q y u) → (∀ y, Antitone (q y)) →
    (∀ s, 0 < w s → ∀ y, y ⊆ s → 0 < q y s) →
    (∑ y, ∑ u, q y u) = ∑ s, w s →
    cost w ≤ ∑ s, w s * price q s

structure EndBounds : Prop where
  lower : ∀ w : Finset I → ℝ, (∀ s, 0 ≤ w s) → (∑ s, w s) ≤ 1 → 0 ≤ cost w
  upper : ∀ w : Finset I → ℝ, (∀ s, 0 ≤ w s) → ∀ M : ℝ, 0 < M → (∑ s, w s) = M →
    cost w ≤ M * (3 * (Fintype.card I : ℝ) * log 2 - log M)

/-- Splitting one class of words by its next symbol. -/
def SplitBound : Prop :=
  ∀ (J : Type) [Fintype J] (p w : J → Finset I → ℝ) (l : ℕ),
    (∀ j x, 0 ≤ p j x) → (∀ x, (∑ j, p j x) ≤ 1) →
    (∀ j s, 0 ≤ w j s) → (∀ j s, 0 < w j s → 1 ≤ (2 : ℝ)^l * avg s (p j)) →
    (∑ j, cost (w j)) ≤ cost (fun s => ∑ j, w j s) +
      (2 * (l : ℝ) * log 2) * ∑ s, ∑ j, w j s

/-- Dropping some of the free coordinates cannot increase cost. -/
def ShrinkBound : Prop :=
  ∀ (A : Type) (U : Finset A) (S T : A → Finset I), (∀ a ∈ U, T a ⊆ S a) →
    cost (hist U T) ≤ cost (hist U S)

end Direct.Repetition.Lists
