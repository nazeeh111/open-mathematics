import PartialConjugation
import GapKernel
import Ramsey
import MarkedCenter
import DihedralOrbit
import AdjacentCentralizer
import OrbitProduct
import TripleProduct
import PerfectCentralizer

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

private theorem cancel_pair (M : Model n A) {x : A} (hx : M.mul x x = M.one) (t : A) :
    M.mul x (M.mul x t) = t := by
  rw [← M.assoc, hx, M.oneMul]

private theorem commutator_formula (M : Model n A) (x y : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    commutator M x y = M.mul (M.mul x y) (M.mul x y) := by
  unfold commutator
  rw [inverse_of_square_one M x hx, inverse_of_square_one M y hy]

theorem involution_commutator_symmetric (M : Model n A) (x y : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    commutator M x y = commutator M y x := by
  have hx' : M.mul x x = M.one := hx
  have hy' : M.mul y y = M.one := hy
  have h : M.mul (commutator M x y) (commutator M y x) = M.one := by
    rw [commutator_formula M x y hx hy, commutator_formula M y x hy hx]
    simp only [M.assoc, cancel_pair M hx', cancel_pair M hy', hx']
  have hs : M.mul (commutator M x y) (commutator M x y) = M.one :=
    commutator_square_one M x y hx hy
  calc
    commutator M x y = M.mul (commutator M x y) M.one := (M.mulOne _).symm
    _ = M.mul (commutator M x y) (M.mul (commutator M x y) (commutator M y x)) := by rw [h]
    _ = commutator M y x := cancel_pair M hs _

theorem commutator_commutes_with_last (M : Model n A) (x y : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    M.mul (commutator M x y) y = M.mul y (commutator M x y) := by
  calc
    M.mul (commutator M x y) y = M.mul x (M.mul y x) := by
      rw [commutator_formula M x y hx hy]
      simp only [M.assoc, show M.mul y y = M.one from hy, M.mulOne]
    _ = M.mul y (commutator M y x) := by
      rw [commutator_formula M y x hy hx]
      simp only [M.assoc, cancel_pair M (show M.mul y y = M.one from hy)]
    _ = M.mul y (commutator M x y) := by rw [involution_commutator_symmetric M y x hy hx]

theorem iterated_commutator_square_one (M : Model n A) (letters : List (Fin n))
    (x : A) (hx : square M.mul x = M.one) :
    square M.mul (letters.foldl (fun a i => commutator M a (M.gen i)) x) = M.one := by
  induction letters generalizing x with
  | nil => exact hx
  | cons i rest ih => exact ih _ (commutator_square_one M x (M.gen i) hx (M.genSq i))

example : Model 4 G4 := canonical 4
example (x : Universal 3) : eraseLast 3 (includePrefix 3 x) = x := erase_include 3 x

#print axioms involution_commutator_symmetric
#print axioms commutator_commutes_with_last
#print axioms commutator_square_one
#print axioms iterated_commutator_square_one
#print axioms markedResidualWord_square_one
#print axioms residualWord_normal_closure_abelian
#print axioms GroupLaws.closure_conjugation
#print axioms canonical
#print axioms unique_lift
#print axioms lift_surjective
#print axioms rel_iff_models
#print axioms gen_ne_one
#print axioms erase_include

end InvolutionVerification

#print axioms UniversalInvolutionGroup.partialConjugation_mul
#print axioms UniversalInvolutionGroup.partialConjugation_bijective
#print axioms UniversalInvolutionGroup.partialConjugationSingle_involutive

#print axioms GapKernel.quotientCertificate
#print axioms GapKernel.nonzero_projection_forces_top

#print axioms UniversalInvolutionGroup.GroupLaws.fourth_product_eq_comm_square
#print axioms UniversalInvolutionGroup.GroupLaws.fourth_eq_of_square_tail
#print axioms UniversalInvolutionGroup.GroupLaws.fourth_pair_eq_of_comm_tail

#print axioms UniversalInvolutionGroup.GroupLaws.comm_self_conj_eq_fourth
#print axioms UniversalInvolutionGroup.Model.conjugates_commute_of_commuting_square_one

#print axioms UniversalInvolutionGroup.GroupLaws.four_vertices_common_bracket

#print axioms UniversalInvolutionGroup.center_of_marked_commutators

#print axioms UniversalInvolutionGroup.GroupLaws.orbit_product

#print axioms UniversalInvolutionGroup.GroupLaws.triple_product_one

#print axioms UniversalInvolutionGroup.GroupLaws.perfect_centralizes_upper

#print axioms UniversalInvolutionGroup.GroupLaws.second_center_commutes_bracket

#print axioms UniversalInvolutionGroup.GroupLaws.comm_conj_eq_comm_bracket

#print axioms UniversalInvolutionGroup.Model.adjacent_commutator_centralizer

#print axioms UniversalInvolutionGroup.CharacteristicTwoBracket.adjacent_left_normed_jacobi

#print axioms DihedralOrbit.named_norms
#print axioms DihedralOrbit.orbit_is_coset
#print axioms DihedralOrbit.dimensions_and_orbit
#print axioms DihedralOrbit.norm_classification
