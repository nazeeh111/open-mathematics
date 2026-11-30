import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace KernelDescent

variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism preserves the order of a prime-power element if it
preserves its last nonidentity power. -/
theorem orderOf_map_of_pow_not_mem_ker (f : G →* H) (x : G) {p n : ℕ}
    (prime : p.Prime) (order : orderOf x = p ^ (n + 1))
    (survives : x ^ (p ^ n) ∉ f.ker) :
    orderOf (f x) = p ^ (n + 1) := by
  letI : Fact p.Prime := ⟨prime⟩
  apply orderOf_eq_prime_pow
  · intro killed
    apply survives
    rw [MonoidHom.mem_ker, map_pow]
    exact killed
  · rw [← map_pow, ← order, pow_orderOf_eq_one, map_one]

/-- Quotienting by a normal subgroup preserves a prime-power order if the
last nonidentity power lies outside the subgroup. -/
theorem orderOf_quotient_of_pow_not_mem (N : Subgroup G) [N.Normal]
    (x : G) {p n : ℕ} (prime : p.Prime) (order : orderOf x = p ^ (n + 1))
    (survives : x ^ (p ^ n) ∉ N) :
    orderOf (x : G ⧸ N) = p ^ (n + 1) := by
  apply orderOf_map_of_pow_not_mem_ker (QuotientGroup.mk' N) x prime order
  rwa [QuotientGroup.ker_mk']

#print axioms orderOf_map_of_pow_not_mem_ker
#print axioms orderOf_quotient_of_pow_not_mem

end KernelDescent
