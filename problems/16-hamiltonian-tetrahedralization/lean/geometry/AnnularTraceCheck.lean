import AnnularTrace

namespace AnnularTraceCheck
open AnnularTrace

/-- Reapply the local bound to an indexed cycle. -/
theorem one_layer {n : ℕ} (p : Equiv.Perm (Fin n))
    (bit : Fin n → Bool) (x y g d : Fin n → ℕ)
    (r : ∀ i, Row (bit i) (bit (p i)) (x (p.symm i))
      (x i) (x (p i)) (y i) (g i) (d i)) :
    (∑ i, weight (d i) (y i)) ≤
    (∑ i, weight (g i) (x i)) + 2*(∑ i, g i) :=
  layer_bound p bit x y g d r

-- Width five with four active contacts. No even length passes.
theorem width_five (l : ℕ) : ¬(Trace 2 1 (2*l) 2 0 ∨ Trace 2 1 (2*l) 1 1) := by
  rw [endpoints_iff (by decide)]
  omega

-- Width six with four active contacts. Every positive even length passes.
theorem width_six (l : ℕ) (hl : 1 ≤ l) :
    Trace 2 2 (2*l) 2 0 ∨ Trace 2 2 (2*l) 1 2 := by
  rw [endpoints_iff (by decide)]
  right
  change 2 % 2 = 0 ∧ 2 ≤ 2*(l*1)
  rw [Nat.mul_one]
  omega

example : Row false true 3 2 3 3 0 1 := by unfold Row; decide +kernel
example : ¬Row true false 3 2 3 3 0 1 := by unfold Row; decide +kernel
example : weight 1 3 = 9 := by decide +kernel

#print axioms one_layer
#print axioms width_five
#print axioms width_six
end AnnularTraceCheck
