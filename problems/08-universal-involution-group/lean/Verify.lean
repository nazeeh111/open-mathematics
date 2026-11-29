import Universal

open UniversalInvolutionGroup

namespace InvolutionVerification

private theorem inverse_of_square_one (M : Model n A) (x : A)
    (h : M.mul x x = M.one) : M.inv x = x := by
  calc
    M.inv x = M.mul (M.inv x) M.one := (M.mulOne _).symm
    _ = M.mul (M.inv x) (M.mul x x) := by rw [h]
    _ = M.mul (M.mul (M.inv x) x) x := (M.assoc _ _ _).symm
    _ = x := by rw [M.invMul, M.oneMul]

def commutator (M : Model n A) (x y : A) : A :=
  M.mul (M.mul (M.inv x) (M.inv y)) (M.mul x y)

theorem commutator_square_one (M : Model n A) (x y : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    square M.mul (commutator M x y) = M.one := by
  unfold commutator
  rw [inverse_of_square_one M x hx, inverse_of_square_one M y hy]
  exact M.pair x y hx hy

theorem iterated_commutator_square_one (M : Model n A) (letters : List (Fin n))
    (x : A) (hx : square M.mul x = M.one) :
    square M.mul (letters.foldl (fun a i => commutator M a (M.gen i)) x) = M.one := by
  induction letters generalizing x with
  | nil => exact hx
  | cons i rest ih => exact ih _ (commutator_square_one M x (M.gen i) hx (M.genSq i))

example : Model 4 G4 := canonical 4
example (x : Universal 3) : eraseLast 3 (includePrefix 3 x) = x := erase_include 3 x

#print axioms commutator_square_one
#print axioms iterated_commutator_square_one
#print axioms canonical
#print axioms unique_lift
#print axioms lift_surjective
#print axioms rel_iff_models
#print axioms gen_ne_one
#print axioms erase_include

end InvolutionVerification
