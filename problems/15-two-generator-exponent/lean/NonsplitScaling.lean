import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic

namespace NonsplitScaling

/-- The coefficient of a self-crossing in the integral class-two power law. -/
theorem twice_choose_two (s : ℕ) : 2 * s.choose 2 = s * (s - 1) := by
  cases s with
  | zero => decide
  | succ n =>
    rw [Nat.mul_comm 2]
    simpa using (Nat.succ_mul_choose_eq n 1).symm

/-- Scaling the fourth-power word by an even power s gives precisely
the two central-coordinate coefficients after factoring out s/2. -/
theorem scaled_integral_coefficient (s c g : ℕ) (even : 2 ∣ s) :
    (s/2) * (2*c + (s-1)*g) = s*c + s.choose 2*g := by
  obtain ⟨m,rfl⟩ := even
  have doubled := twice_choose_two (2*m)
  rw [Nat.mul_assoc] at doubled
  have hc : (2*m).choose 2 = m * (2*m-1) := by omega
  rw [hc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm m 2]

/-- Negating the exponent-eight central coordinate in Z/4 gives the
coefficient at every positive scale divisible by four. -/
theorem higher_scale (s : ℕ) (positive : 0 < s) (multiple : 4 ∣ s) (c g : ZMod 4) :
    2*c + ((s-1 : ℕ) : ZMod 4)*g = -(2*c + g) := by
  have residue := (ZMod.natCast_zmod_eq_zero_iff_dvd s 4).2 multiple
  rw [Nat.cast_sub (by omega : 1 ≤ s), residue, Nat.cast_one]
  have h : ∀ a b : ZMod 4, 2*a + (0-1)*b = -(2*a+b) := by decide
  exact h c g

#print axioms twice_choose_two
#print axioms scaled_integral_coefficient
#print axioms higher_scale
end NonsplitScaling
