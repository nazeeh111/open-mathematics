import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Ring.Commute

namespace ErasureProjection

variable {A ι : Type*} [AddCommGroup A]

/-- Apply the product of the complementary endomorphisms to an element killed
by every erasure. -/
theorem prod_apply_eq_self (erase : ι → AddMonoid.End A) (colors : List ι) (x : A)
    (killed : ∀ i ∈ colors, erase i x = 0) :
    (colors.map (fun i => 1 - erase i)).prod x = x := by
  induction colors with
  | nil => rfl
  | cons i colors ih =>
    rw [List.map_cons, List.prod_cons, AddMonoid.End.coe_mul, Function.comp_apply]
    rw [ih (fun j hj => killed j (List.mem_cons_of_mem i hj))]
    change x - erase i x = x
    rw [killed i List.mem_cons_self, sub_zero]

/-- If some erasure fixes the element, the product of the complementary
endomorphisms kills it. -/
theorem prod_apply_eq_zero (erase : ι → AddMonoid.End A)
    (commutes : ∀ i j, Commute (erase i) (erase j))
    (colors : List ι) (x : A) (fixed : ∃ i ∈ colors, erase i x = x) :
    (colors.map (fun i => 1 - erase i)).prod x = 0 := by
  induction colors with
  | nil => simp at fixed
  | cons i colors ih =>
    obtain ⟨j, hj, hx⟩ := fixed
    rw [List.mem_cons] at hj
    rw [List.map_cons, List.prod_cons]
    rcases hj with rfl | hj
    · have commute : Commute (1 - erase j) (colors.map (fun i => 1 - erase i)).prod := by
        apply Commute.list_prod_right
        intro f hf
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
        exact (Commute.one_right _).sub_right
          ((Commute.one_left _).sub_left (commutes j i))
      rw [commute.eq, AddMonoid.End.coe_mul, Function.comp_apply]
      have zero : (1 - erase j) x = 0 := by
        change x - erase j x = 0
        rw [hx, sub_self]
      rw [zero, map_zero]
    · rw [AddMonoid.End.coe_mul, Function.comp_apply, ih ⟨j, hj, hx⟩, map_zero]

/-- A finite family of commuting erasures whose fixed points cover a
generating set has zero product of the complementary endomorphisms. -/
theorem prod_eq_zero_of_generators (erase : ι → AddMonoid.End A)
    (commutes : ∀ i j, Commute (erase i) (erase j))
    (colors : List ι) (generators : Set A) (generates : AddSubgroup.closure generators = ⊤)
    (fixed : ∀ x ∈ generators, ∃ i ∈ colors, erase i x = x) :
    (colors.map (fun i => 1 - erase i)).prod = 0 := by
  let projection := (colors.map (fun i => 1 - erase i)).prod
  have contained : AddSubgroup.closure generators ≤ projection.ker := by
    apply (AddSubgroup.closure_le projection.ker).mpr
    intro x hx
    exact prod_apply_eq_zero erase commutes colors x (fixed x hx)
  apply AddMonoidHom.ext
  intro x
  have member : x ∈ AddSubgroup.closure generators := by simp [generates]
  exact contained member

#print axioms prod_apply_eq_self
#print axioms prod_eq_zero_of_generators

end ErasureProjection
