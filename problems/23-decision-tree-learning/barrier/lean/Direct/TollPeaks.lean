import Direct.CrownPort

/-! Choose a tallest preferred slot to preserve a cap. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {p m : I} {r k : ℕ} {u v : I → ℕ}

def incurs (u : I → ℕ) (p : I) (r : ℕ) := ∀ i, u i + (if i = p then 0 else 1) ≤ r

/-- Choosing a tallest slot preserves any feasible cap, even when
the incoming slot costs have been lowered independently. -/
theorem prefer_max (dominates : ∀ i, v i ≤ u i) (possible : incurs u p r)
    (large : ∀ i, v i ≤ v m) : incurs v m r := by
  intro i
  have a := possible i
  have b := dominates i
  by_cases first : i = m
  · rw [if_pos first]
    omega
  rw [if_neg first]
  by_cases other : i = p
  · have ne : m ≠ p := fun e => first (other.trans e.symm)
    have c := possible m
    rw [if_neg ne] at c
    have := dominates m
    have := large i
    omega
  rw [if_neg other] at a
  omega

theorem marked (u : I → ℕ) (p : I) (r : ℕ) (v : I → ℕ)
    (bounds : ∀ i, u i + v i ≤ r)
    (positive : ∀ i, i ≠ p → 1 ≤ v i) : incurs u p r := by
  intro i
  have := bounds i
  by_cases first : i = p
  · rw [if_pos first]
    omega
  have := positive i first
  rw [if_neg first]
  omega

theorem height_step {a b : ℕ} (cost : a ≤ (k-1)*b) (t : ℕ)
    (fee : t ≤ k-1) : a+t ≤ (k-1)*(b+1) := by
  rw [Nat.mul_succ]
  exact Nat.add_le_add cost fee

theorem split_charge {a b c : ℕ} (pa : 1 ≤ a) (pb : 1 ≤ b) (m : a+b-1 ≤ c) :
    (a-1) + (b-1) ≤ c-1 := by omega

end Direct.Toll
