import Finiteness
import RefinementWord

open UniversalInvolutionGroup

example : ∃ l : List (Universal 4), ∀ g, g ∈ l := g4_finite

example : ∃ n, ∀ g : Universal 4, (canonical 4).groupLaws.UpperTerm n g := g4_nilpotent

example : ∃ n, ∀ g : Universal 4, (canonical 4).groupLaws.iterateSquare n g = one :=
  g4_binary_exponent

example (G : Model 4 A) (h : ∀ x, ∃ t, eval G t = x) : ∃ l : List A, ∀ x, x ∈ l :=
  four_mark_finite G h

example (i : Fin 4) : gen i ≠ one := gen_ne_one i
example {i j : Fin 4} (h : i ≠ j) : gen i ≠ gen j := g4_mark_distinct h
example (x : Universal 4) : ∃ t, eval (canonical 4) t = x := g4_generated x

#print axioms UniversalInvolutionGroup.gen_ne_one
#print axioms UniversalInvolutionGroup.g4_mark_distinct
#print axioms UniversalInvolutionGroup.g4_generated
#print axioms UniversalInvolutionGroup.ColourDescent.seed
#print axioms UniversalInvolutionGroup.ColourDescent.Small.complement
#print axioms UniversalInvolutionGroup.g4_nilpotent
#print axioms UniversalInvolutionGroup.g4_binary_exponent
#print axioms UniversalInvolutionGroup.g4_finite
#print axioms UniversalInvolutionGroup.four_mark_finite
#print axioms UniversalInvolutionGroup.Model.refinement_square
#print axioms UniversalInvolutionGroup.Model.refinement_relation
