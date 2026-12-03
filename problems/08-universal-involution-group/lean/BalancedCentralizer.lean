import BalancedRelative

namespace UniversalInvolutionGroup.BalancedCentralizer

open CayleyRelators

private def plainWitness : Witness 4 :=
  .comm (.comm (.comm (.mark 1) (.mark 3)) (.mark 2)) (.mark 3)

def plain : List (Fin 4) := plainWitness.word

def guard : List (Fin 4) := red ([0] ++ plain.reverse ++ [0] ++ plain)

private theorem value_mark (M : Model n A) (i : Fin n) : value M [i] = M.gen i :=
  M.oneMul _

private theorem plain_value (M : Model 4 A) :
    value M plain = BalancedRelative.W M (M.gen 1) (M.gen 2) := by
  change value M (Witness.comm (.comm (.comm (.mark 1) (.mark 3)) (.mark 2)) (.mark 3)).word = _
  simp only [Witness.value_comm]
  simp only [Witness.word, value_mark, BalancedRelative.W]

theorem guard_value (M : Model 4 A) :
    value M guard = M.groupLaws.comm (M.gen 0)
      (BalancedRelative.W M (M.gen 1) (M.gen 2)) := by
  unfold guard
  have hr : value M (red ([0] ++ plain.reverse ++ [0] ++ plain)) =
      value M ([0] ++ plain.reverse ++ [0] ++ plain) :=
    walk_red M M.one _
  rw [hr]
  simp only [value_append, value_reverse, value_mark, plain_value]
  have hi : M.inv (M.gen 0) = M.gen 0 := M.groupLaws.inverse_unique (M.genSq 0)
  simp only [GroupLaws.comm, Model.groupLaws, hi, M.assoc]

private theorem erased_guard (M : Model 4 A) :
    value (BalancedTrace.erased M) guard = M.one := by
  rw [guard_value]
  have he : (BalancedTrace.erased M).gen 0 = M.one := by
    change BalancedTrace.eraseMark M 0 = M.one
    simp [BalancedTrace.eraseMark]
  rw [he]
  change M.groupLaws.comm M.one _ = M.one
  have hi : M.inv M.one = M.one := M.groupLaws.inverse_unique (M.oneMul M.one)
  simp only [GroupLaws.comm, Model.groupLaws, hi, M.oneMul, M.invMul]

/-- Semantic transfer of a checked guard trace to actual group commutation. -/
theorem commutes_of_guard_eq (M : Model 4 A)
    (he : value M guard = value (BalancedTrace.erased M) guard) :
    M.groupLaws.Commutes (M.gen 0)
      (BalancedRelative.W M (M.gen 1) (M.gen 2)) := by
  apply M.groupLaws.comm_eq_one_iff.mp
  rw [← guard_value]
  exact he.trans (erased_guard M)

/-- The checked sparse guard forces actual commutation, without any
nilpotency hypothesis on the model. -/
theorem centralizes (M : Model 4 A)
    (htx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (htz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) :
    M.groupLaws.Commutes (M.gen 0)
      (BalancedRelative.W M (M.gen 1) (M.gen 2)) := by
  apply commutes_of_guard_eq M
  exact BalancedTrace.guard_eq M htx htz

end UniversalInvolutionGroup.BalancedCentralizer
