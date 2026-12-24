import Cubic.Pattern

/-!
Edge factors for a subcubic induction. The combinatorial statements work with
an abstract nonnegative symmetric price. We substitute the biclique cost later.
-/
noncomputable section
namespace Cubic
open Finset
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]

abbrev Price (S : Type*) := (S → ℝ) → (S → ℝ) → ℕ → ℕ → ℝ

structure Prices (κ : Price S) (μ : S → ℝ) : Prop where
  nn : ∀ {m n : S → ℝ}, (∀ i, 0 ≤ m i) → (∀ i, 0 ≤ n i) → ∀ d e, 0 ≤ κ m n d e
  symm : ∀ m n d e, κ m n d e = κ n m e d
  large : 1 ≤ κ μ μ 3 3

structure Valid (E : Edges V) (m : V → S → ℝ) (μ : S → ℝ) : Prop where
  simple : E.Simple
  capped : ∀ u, E.deg u ≤ 3
  nn : ∀ v i, 0 ≤ m v i
  tri : ∀ u, E.Tri u → E.deg u = 3 ∧ m u = μ

noncomputable def edgeFee (κ : Price S) (E : Edges V) (m : V → S → ℝ) (e : V × V) : ℝ :=
  κ (m e.1) (m e.2) (E.deg e.1) (E.deg e.2)

noncomputable def isoFee (E : Edges V) (m : V → S → ℝ) (v : V) : ℝ :=
  if E.deg v = 0 then ∑ i, m v i else 1

noncomputable def bound (κ : Price S) (E : Edges V) (m : V → S → ℝ) : ℝ :=
  (∏ v, isoFee E m v) * ∏ e ∈ E, edgeFee κ E m e

noncomputable def outside (E : Edges V) (D : Finset V) : Edges V :=
  E.filter fun e => e.1 ∉ D ∧ e.2 ∉ D

def TwoBound (κ : Price S) (W : Matrix S S ℝ) (μ : S → ℝ) (η : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ 2 →
    (∑ x, μ x * ∑ y, μ y * W x y *
      (κ (tilt W μ x) (tilt W μ x) 2 2 * κ (tilt W μ y) (tilt W μ y) 2 2 *
       κ (tilt W μ x) (tilt W μ y) 2 2 ^ k *
       κ (tilt W μ x) μ 2 3 ^ (2-k) * κ (tilt W μ y) μ 2 3 ^ (2-k))) ≤
    η ^ 2 * (κ μ μ 3 3) ^ (11-k)

end Cubic
