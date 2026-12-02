import Std

namespace APNCoordinates

variable {K : Type}
def Injects (u : K → K) := ∀ ⦃x y⦄, u x = u y → x = y
def Covers (u : K → K) := ∀ z, ∃ x, u x = z
def Bijects (u : K → K) := Injects u ∧ Covers u

-- The coordinates of the transformed graph, parameterized by its original input.
theorem criterion (u v : K → K)
    (pairInj : ∀ ⦃x y⦄, u x = u y → v x = v y → x = y) :
    (∃ g : K → K, Bijects g ∧
      (∀ z w, (∃ x, u x = z ∧ v x = w) ↔ w = g z)) ↔
    Bijects u ∧ Bijects v := by
  constructor
  · rintro ⟨g,⟨ig,sg⟩,graph⟩
    have onGraph (x) : v x = g (u x) := (graph _ _).mp ⟨x,rfl,rfl⟩
    have iu : Injects u := fun {_ _} h => pairInj h ((onGraph _).trans ((congrArg g h).trans (onGraph _).symm))
    refine ⟨⟨iu,fun z => ?_⟩,⟨fun {_ _} h => iu (ig ((onGraph _).symm.trans (h.trans (onGraph _)))), fun w => ?_⟩⟩
    · obtain ⟨x,h,_⟩ := (graph z _).mpr rfl
      exact ⟨x,h⟩
    · obtain ⟨z,h⟩ := sg w
      obtain ⟨x,_,h'⟩ := (graph z w).mpr h.symm
      exact ⟨x,h'⟩
  · rintro ⟨⟨iu,su⟩,⟨iv,sv⟩⟩
    let i := fun z => Classical.choose (su z)
    have hi (z) : u (i z) = z := Classical.choose_spec (su z)
    have left (x) : i (u x) = x := iu (hi (u x))
    refine ⟨fun z => v (i z),⟨fun {x y} h => (hi x).symm.trans ((congrArg u (iv h)).trans (hi y)),?_⟩,?_⟩
    · intro w
      obtain ⟨x,h⟩ := sv w
      exact ⟨u x, (congrArg v (left x)).trans h⟩
    · intro z w
      constructor
      · rintro ⟨x,rfl,rfl⟩
        exact (congrArg v (left x)).symm
      · intro h
        exact ⟨i z, hi z,h.symm⟩

#print axioms criterion
end APNCoordinates
