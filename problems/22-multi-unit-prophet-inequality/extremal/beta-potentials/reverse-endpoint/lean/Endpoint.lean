import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Ring

open Filter Finset
open scoped BigOperators Topology

namespace Prophet58.ReverseEndpoint

/-- Reversed Bernstein sum at horizon n+1. Index j counts failures. -/
def averaged (n : ℕ) (S : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) *
    S (n + 1 - j) * a ^ (n + 1 - j) * (1 - a) ^ j

def remainder (n : ℕ) (S : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), ((n + 1).choose (j + 1) : ℝ) *
    S (n - j) * a ^ (n - j) * (1 - a) ^ j

theorem averaged_factor (n : ℕ) (S : ℕ → ℝ) (hS : S (n + 1) = 0) (a : ℝ) :
    averaged n S a = (1 - a) * remainder n S a := by
  unfold averaged remainder
  rw [sum_range_succ']
  simp only [Nat.sub_zero, hS, mul_zero, zero_mul, add_zero, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_sub_add_right, pow_succ (1 - a) j]
  ring

theorem remainder_at_one (n : ℕ) (S : ℕ → ℝ) :
    remainder n S 1 = (n + 1 : ℕ) * S n := by
  rw [remainder, sum_range_succ']
  simp

/-- The lower inequality and the limits are inputs. The conclusion
extracts the next-to-last slack without a division at the endpoint. -/
theorem extract {T : Type*} {l : Filter T} [NeBot l]
    (n : ℕ) (S : ℕ → ℝ) (a g : T → ℝ) (g₀ : ℝ)
    (hS : S (n + 1) = 0)
    (ha : Tendsto a l (𝓝 1)) (hg : Tendsto g l (𝓝 g₀))
    (hbelow : ∀ᶠ t in l, a t < 1)
    (hbound : ∀ᶠ t in l, (1 - a t) * g t ≤ averaged n S (a t)) :
    g₀ ≤ (n + 1 : ℕ) * S n := by
  have hc : Continuous (remainder n S) := by
    unfold remainder
    apply continuous_finset_sum
    intro j _
    exact ((continuous_const.mul (continuous_id.pow _))).mul
      ((continuous_const.sub continuous_id).pow _)
  have hlim := (hc.continuousAt (x := 1)).tendsto.comp ha
  rw [remainder_at_one] at hlim
  apply le_of_tendsto_of_tendsto hg hlim
  filter_upwards [hbelow, hbound] with t ht hb
  rw [averaged_factor n S hS] at hb
  exact le_of_mul_le_mul_left hb (sub_pos.mpr ht)

#print axioms averaged_factor
#print axioms extract

end Prophet58.ReverseEndpoint
