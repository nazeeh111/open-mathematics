import Cubic.Account

/-! The analytic inequalities used in the one-vertex step. Each exponent in
the graph induction is integral, allowing an explicit sum of reciprocals. -/
noncomputable section
namespace Cubic
open Finset
variable {S : Type*} [Fintype S]

/-- Each factor is constant in the root spin, or has an integral moment
bound. In the latter case p is the reciprocal of that moment's order. -/
structure Estimate (m f : S → ℝ) (p c : ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  cn : 0 ≤ c
  val : (p = 0 ∧ ∀ x, f x = c) ∨
    ∃ n : ℕ, 0 < n ∧ p = 1 / (n : ℝ) ∧ (∑ x, m x * f x ^ n) ≤ c ^ n

def ProductRule (I S : Type*) [Fintype S] : Prop :=
  ∀ (t : Finset I) (m : S → ℝ) (f : I → S → ℝ) (p c : I → ℝ),
    (∀ x, 0 ≤ m x) → (∀ i ∈ t, Estimate m (f i) (p i) (c i)) →
    (∑ i ∈ t, p i) = 1 → (∑ x, m x * ∏ i ∈ t, f i x) ≤ ∏ i ∈ t, c i

/-- σ is the share of an old edge factor charged at each remaining edge
of the neighbour. Its last argument is the degree before deletion. -/
structure SingleBounds (κ σ : Price S) (W : Matrix S S ℝ) (μ : S → ℝ) (η : ℝ) : Prop where
  discount : 0 ≤ η
  nn : ∀ {m n : S → ℝ}, (∀ i, 0 ≤ m i) → (∀ i, 0 ≤ n i) → ∀ r d, 0 ≤ σ m n r d
  split : ∀ {m n : S → ℝ} {r d : ℕ}, (∀ i, 0 ≤ m i) → (∀ i, 0 ≤ n i) →
    2 ≤ d → σ m n r d ^ (d-1) = κ m n r d
  leaf : ∀ {m n : S → ℝ} {r : ℕ}, (∀ i, 0 ≤ m i) → (∀ i, 0 ≤ n i) → 0 < r →
    (∑ x, m x * (∑ y, tilt W n x y) ^ r) ≤ κ m n r 1 ^ r
  path : ∀ {m n l : S → ℝ} {r d e : ℕ}, (∀ i, 0 ≤ m i) → (∀ i, 0 ≤ n i) →
    (∀ i, 0 ≤ l i) → 2 ≤ d → 1 ≤ e → e ≤ r →
    (∑ x, m x * κ (tilt W n x) l (d - 1) e ^ (r * (d - 1))) ≤
      (κ n l d e * σ m n r d) ^ (r * (d - 1))
  internal :
    (∑ x, μ x * κ (tilt W μ x) (tilt W μ x) 2 2 ^ 3) ≤
      (η * (κ μ μ 3 3 * (σ μ μ 3 3 * σ μ μ 3 3))) ^ 3

end Cubic
