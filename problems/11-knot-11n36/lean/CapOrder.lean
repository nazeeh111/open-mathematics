import Std

namespace CapOrder

/-- If a group of order d² has a cyclic quotient of positive order q
dividing d, then d divides the kernel order t. The last hypothesis passes
this divisibility on to the original filled homology order. -/
theorem doubleTargetDividesSource (d q t source : Nat)
    (hq : 0 < q) (hqd : q ∣ d) (horder : d*d = t*q)
    (hsource : t ∣ source) : d ∣ source := by
  obtain ⟨m, hm⟩ := hqd
  have h : (d*m)*q = t*q := calc
    (d*m)*q = d*(q*m) := by rw [Nat.mul_assoc, Nat.mul_comm m q]
    _ = d*d := by rw [← hm]
    _ = t*q := horder
  exact Nat.dvd_trans ⟨m, (Nat.mul_right_cancel hq h).symm⟩ hsource

theorem divisors67 (d : Nat) (h : d ∣ 67) : d = 1 ∨ d = 67 := by
  have bounded := Nat.le_of_dvd (by decide : 0 < 67) h
  let i : Fin 68 := ⟨d, by omega⟩
  have table : ∀ j : Fin 68, j.val ∣ 67 → j.val = 1 ∨ j.val = 67 := by decide
  exact table i h

end CapOrder
