import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Set.Image

namespace PowerValueAlgebra

/-- A right-stable set containing a square-zero perturbation of one is the whole ring. -/
theorem eq_univ_of_one_add_square_zero {R : Type*} [Ring R]
    (J : Set R) (right_stable : ∀ x ∈ J, ∀ y : R, x * y ∈ J)
    (r : R) (hr : r * r = 0) (h : 1 + r ∈ J) : J = Set.univ := by
  have product : (1 + r) * (1 - r) = 1 := by
    simp [mul_sub, add_mul, hr]
  have one_mem : (1 : R) ∈ J := product ▸ right_stable (1 + r) h (1 - r)
  apply Set.eq_univ_of_forall
  intro x
  simpa only [one_mul] using right_stable 1 one_mem x

/-- Recover the unit from any relation whose image is the unit modulo a
square-zero kernel. The relation set needs only closure under right multiplication. -/
theorem eq_univ_of_one_mem_image {R S : Type*} [Ring R] [Ring S]
    (π : R →+* S) (J : Set R) (right_stable : ∀ x ∈ J, ∀ y : R, x * y ∈ J)
    (square_zero : ∀ r, π r = 0 → r * r = 0)
    (one_mem_image : 1 ∈ π '' J) : J = Set.univ := by
  obtain ⟨j, hj, hπ⟩ := one_mem_image
  have kernel : π (j - 1) = 0 := by
    rw [map_sub, map_one, hπ, sub_self]
  have mem : 1 + (j - 1) ∈ J := by
    rwa [add_comm, sub_add_cancel]
  exact eq_univ_of_one_add_square_zero J right_stable (j - 1)
    (square_zero (j - 1) kernel) mem

#print axioms eq_univ_of_one_add_square_zero
#print axioms eq_univ_of_one_mem_image

end PowerValueAlgebra
