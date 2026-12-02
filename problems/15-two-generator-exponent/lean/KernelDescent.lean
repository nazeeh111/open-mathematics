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

/-- Write b = n+2. If x^p belongs to the distinguished kernel K and L
contains its elements killed by p^n, a quotient order of p² forces the
full possible order p^b upstairs. -/
theorem maximal_order_of_quotient_order_sq (K L : Subgroup G) [L.Normal]
    (x : G) {p n : ℕ} (prime : p.Prime) (kernelPower : x^p ∈ K)
    (contains : ∀ y ∈ K, y^(p^n) = 1 → y ∈ L)
    (bound : x^(p^(n+2)) = 1) (imageOrder : orderOf (x : G ⧸ L) = p^2) :
    orderOf x = p^(n+2) := by
  letI : Fact p.Prime := ⟨prime⟩
  apply orderOf_eq_prime_pow
  · intro small
    have killed : (x^p)^(p^n) = 1 := by
      rw [← pow_mul, Nat.mul_comm p, ← pow_succ]
      exact small
    have hL := contains (x^p) kernelPower killed
    have hi : ((x : G ⧸ L)^p) = 1 := by
      change (QuotientGroup.mk' L x)^p = 1
      rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hL
    have divides := orderOf_dvd_of_pow_eq_one hi
    rw [imageOrder] at divides
    have le := Nat.le_of_dvd prime.pos divides
    have gt : p < p^2 := by
      simpa using (Nat.pow_lt_pow_right prime.one_lt (show 1 < 2 by decide))
    omega
  · exact bound

#print axioms maximal_order_of_quotient_order_sq
#print axioms orderOf_map_of_pow_not_mem_ker
#print axioms orderOf_quotient_of_pow_not_mem

end KernelDescent
