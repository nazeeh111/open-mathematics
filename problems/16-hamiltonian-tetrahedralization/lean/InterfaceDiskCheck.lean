import InterfaceDisk

open InterfaceDisk

theorem obstruction :
    ∀ f : Nat → Bool, (∀ t ∈ tiles, ∀ c : Bool, ∃ v ∈ t, f v = c) →
      (∀ x ∈ List.range 23, ∀ y ∈ List.range 23,
        f y = f x → Reaches f (f x) x y) →
      f 8 = true → f 11 = false → f 13 = false → False :=
  InterfaceDisk.no_turn

theorem tours :
    checkTour flipped doubles 8 atFlat = true ∧
    checkTour triangles doubles 13 atThirteen = true ∧
    checkTour triangles doubles 11 atEleven = true ∧
    checkTour triangles ([0,1] :: doubles) 8 atExtra = true :=
  InterfaceDisk.positive_orders

example : checkTour triangles doubles 8 atFlat = false := by decide +kernel
example : checkTour triangles doubles 8 atExtra = false := by decide +kernel

#print axioms obstruction
#print axioms tours
#print axioms InterfaceDisk.valid_barriers
#print axioms InterfaceDisk.certified
#print axioms InterfaceDisk.labels
