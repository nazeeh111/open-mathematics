import Direct.TollRound

/-! Reserve a whole unit for rounding when the parent and child counts are close. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {h k v a b r : ℕ}

def scale (k : ℕ) := 4*k * (22+9*binary k)

theorem scale_pos (p : 0 < k) : 0 < scale k :=
  Nat.mul_pos (by omega) (by omega)

theorem relative (h v : ℕ) (pos : 0 < h) :
    ∃ r : ℕ, 0 < r ∧ v ≤ h*2^r ∧ (r = 1 ∨ h*2^(r-1) < v) := by
  have ex : ∃ n : ℕ, v ≤ h * 2^n :=
    ⟨binary v,(binary_up _).trans (Nat.le_mul_of_pos_left _ pos)⟩
  let n := Nat.find ex
  have high : v ≤ h * 2^n := Nat.find_spec ex
  by_cases small : n ≤ 1
  · exact ⟨1,by decide,high.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < (2:ℕ)) small)),Or.inl rfl⟩
  refine ⟨n,by omega,high,Or.inr ?_⟩
  by_contra bad
  have p : n ≤ n - 1 := Nat.find_min' ex (le_of_not_gt bad)
  omega

theorem binary_relative (pos : 0 < h) (high : v ≤ h*2^r)
    (p : a*h^9 ≤ (2*k*v)^9) : binary a ≤ (1+binary k+r)*9 := by
  have u : 2*k*v ≤ (2^(1+binary k+r))*h := by
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (binary_up k)) high)
    rw [pow_add,pow_add,pow_one]
    exact le_of_eq (by ring)
  have t := p.trans (Nat.pow_le_pow_left u 9)
  rw [Nat.mul_pow,← pow_mul] at t
  apply binary_le
  exact Nat.le_of_mul_le_mul_right t (pow_pos pos 9)

theorem combined (ph : 0 < h) (pr : 0 < r) (high : v ≤ h*2^r)
    (p : a*h^9 ≤ (2*k*v)^9) (q : b*h^9 ≤ (2*k*v)^9) :
    limit k a + limit k b ≤ scale k * r := by
  have x := binary_relative ph high p
  have y := binary_relative ph high q
  have m := Nat.le_mul_of_pos_right (binary k) pr
  calc
    _ = 2*k * (binary a + 1 + (binary b + 1)) := by unfold limit;ring
    _ ≤ 2*k * (2 * (22+9*binary k) * r) := by
      apply Nat.mul_le_mul_left
      rw [Nat.mul_assoc 2 (22+9*binary k) r,Nat.add_mul 22 _ _,Nat.mul_assoc 9 (binary k) r]
      omega
    _ = _ := by unfold scale;ring

end Direct.Toll
