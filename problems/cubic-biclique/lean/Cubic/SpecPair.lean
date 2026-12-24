import Cubic.SpecPairBound
import Cubic.Triangles

/-! Inductive step for simultaneous conditioning at adjacent vertices on
distinct triangles. The analytic inequality is supplied by `TwoBound`. -/

noncomputable section
namespace Cubic

open Finset PairStep

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
  {E : Edges V} {W : Matrix S S ℝ} {μ : S → ℝ} {m : V → S → ℝ} {w t : V}
  {κ : Price S} {η : ℝ}

/-- Isolate the two central vertices and use the two-spin estimate to pay
for every edge meeting their two triangles. -/
theorem two_step (h : Normal W μ) (hv : Valid E m μ) (hp : Prices κ μ)
    (hpair : E.Pair w t) (hη : 0 ≤ η) (h2 : TwoBound κ W μ η)
    (ih : ∀ (F : Edges V) (n : V → S → ℝ), F.card < E.card →
      Valid F n μ → part F W n ≤ η ^ F.triangles.card * bound κ F n) :
    part E W m ≤ η ^ E.triangles.card * bound κ E m := by
  let k := crossCount (residual E w t) (E.wing w t) (E.wing t w)
  let c := η ^ (residual E w t).triangles.card * fixedPrice κ E m w t
  let f (x y : S) := localPrice κ μ (tilt W μ x) (tilt W μ y) 2 k
  have hk : k ≤ 2 := (pair_counts hv hpair).le_two
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg hη _) (fixed_nonneg hv hp)
  have hlt : (residual E w t).card < E.card := by
    have := residual_card hv hpair
    omega
  rw [part_two hv hpair h, bound_before hv hpair hp]
  calc
    _ ≤ ∑ x, μ x * ∑ y, μ y * W x y * (c * f x y) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (h.mass x)
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (h.mass y) (h.nonneg x y))
      exact (ih _ _ hlt (shifted_valid hv hpair h x y)).trans_eq
        (by rw [bound_after hv hpair h hp x y, ← mul_assoc])
    _ = c * (∑ x, μ x * ∑ y, μ y * W x y * f x y) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_left_comm c, mul_sum _ _ c]
      congr 1
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ c * (η ^ 2 * κ μ μ 3 3 ^ (11-k)) := mul_le_mul_of_nonneg_left (h2 k hk) hc
    _ = _ := by
      rw [Edges.triangles_pair hv hpair, pow_add]
      unfold c k
      ac_rfl

end Cubic
