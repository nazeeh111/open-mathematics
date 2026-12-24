import Cubic.Triangles

/-! Data for successive deletions at distance two. -/
noncomputable section
namespace Cubic.Stability
open Finset Edges
variable {V S : Type*} [DecidableEq V]

def Clean (E : Edges V) (m : V → S → ℝ) (μ : S → ℝ) (w : V) : Prop :=
  ∀ v, (v = w ∨ E.Adj w v ∨ ∃ a, E.Adj w a ∧ E.Adj a v) →
    E.deg v = 3 ∧ m v = μ ∧ ¬ E.Tri v

structure Site (E : Edges V) (m : V → S → ℝ) (μ : S → ℝ) (w t : V) : Prop where
  ne : w ≠ t
  apart : ¬ E.Adj w t
  common : ∃ u, E.Adj w u ∧ E.Adj t u
  path : ∃ v z, E.Adj t v ∧ E.Adj v z ∧ z ≠ t ∧ ¬ E.Adj w v ∧ ¬ E.Adj w z
  first : Clean E m μ w
  second : Clean E m μ t

/-- The remaining sites work for every spin pair at the current site. -/
inductive Plan (W : Matrix S S ℝ) (μ : S → ℝ) :
    Edges V → (V → S → ℝ) → ℕ → Prop where
  | done (E : Edges V) (m : V → S → ℝ) : Plan W μ E m 0
  | step {E : Edges V} {m : V → S → ℝ} {n : ℕ} {w t : V} (site : Site E m μ w t)
      (tail : ∀ x y, Plan W μ ((E.drop w).drop t)
        (after (E.drop w) W μ (after E W μ m w x) t y) n) : Plan W μ E m (n+1)

variable [Fintype V]

/-- The two sets are the two classes of a whole K₃,₃ component. -/
def InK33 (E : Edges V) (w : V) : Prop :=
  ∃ A B : Finset V, w ∈ A ∧ A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
    (∀ a ∈ A, E.nbr a = B) ∧ (∀ b ∈ B, E.nbr b = A)

open scoped Classical in
noncomputable def outsideCount (E : Edges V) : ℕ := (univ.filter (fun w => ¬ InK33 E w)).card

end Cubic.Stability
