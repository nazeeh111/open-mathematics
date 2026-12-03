import FirstConjugatorTrace

namespace UniversalInvolutionGroup.FirstConjugator

open CayleyRelators
open BalancedTrace (eraseMark eraseSq erased)
open FirstConjugatorTrace

private theorem value_mark (M : Model n A) (i : Fin n) : value M [i] = M.gen i :=
  M.oneMul _

private def actual (M : Model n A) : Witness n → A
  | .mark i => M.gen i
  | .conj w byWord => M.groupLaws.conj (actual M w) (value M byWord)
  | .comm u v => M.groupLaws.comm (actual M u) (actual M v)

private theorem witness_actual (M : Model n A) (w : Witness n) :
    value M w.word = actual M w := by
  induction w with
  | mark i => exact value_mark M i
  | conj w p ih =>
    simp only [Witness.word, actual, value_append, value_reverse, ih,
      GroupLaws.conj, Model.groupLaws, M.assoc]
  | comm u v hu hv =>
    rw [Witness.value_comm, hu, hv]
    rfl

private theorem comm_one_left (G : GroupLaws A) (x : A) : G.comm G.one x = G.one := by
  have h : G.Commutes G.one x := (G.oneMul x).trans (G.mulOne x).symm
  exact G.comm_eq_one_iff.mpr h

private theorem comm_one_right (G : GroupLaws A) (x : A) : G.comm x G.one = G.one := by
  have h : G.Commutes x G.one := (G.mulOne x).trans (G.oneMul x).symm
  exact G.comm_eq_one_iff.mpr h

private theorem erased_zero (M : Model 4 A) : (erased M).gen 0 = (erased M).groupLaws.one := by
  change eraseMark M 0 = M.one
  simp [eraseMark]

private theorem red_value (M : Model n A) (w : List (Fin n)) :
    value M (red w) = value M w :=
  walk_red M M.one w

private theorem twisted_value (M : Model 4 A) {w : List (Fin 4)}
    (erases : value (erased M) w = M.one) :
    TwistedPaths.walk M (eraseMark M) M.one (red w) = value M w := by
  rw [TwistedPaths.walk_eq M (eraseMark M) (eraseSq M)]
  change M.mul (M.inv (value (erased M) (red w))) (M.mul M.one (value M (red w))) = _
  have hi : M.inv M.one = M.one := M.groupLaws.inverse_unique (M.oneMul M.one)
  rw [red_value, red_value, erases, hi, M.oneMul, M.oneMul]

private def transportLW : Witness 4 :=
  .comm (.mark 0) (.comm (.comm (.mark 1) (.mark 3)) (.mark 2))

private def transportRW : Witness 4 :=
  .comm (.comm (.comm (.mark 0) (.mark 3)) (.mark 1)) (.mark 2)

private def splitLW : Witness 4 :=
  .comm (.mark 0) (.comm (.comm (.mark 1) (.mark 2)) (.mark 3))

private def factorOneW : Witness 4 :=
  .comm (.comm (.comm (.mark 0) (.mark 3)) (.mark 2)) (.mark 1)

private def factorTwoW : Witness 4 :=
  .comm (.comm (.mark 0) (.comm (.mark 1) (.mark 3))) (.mark 2)

private theorem transportL_erases (M : Model 4 A) : value (erased M) transportLeft = M.one := by
  change value (erased M) transportLW.word = _
  rw [witness_actual]
  simp only [transportLW, actual, erased_zero, comm_one_left]
  rfl

private theorem transportR_erases (M : Model 4 A) : value (erased M) transportRight = M.one := by
  change value (erased M) transportRW.word = _
  rw [witness_actual]
  simp only [transportRW, actual, erased_zero, comm_one_left]
  rfl

private theorem splitL_erases (M : Model 4 A) : value (erased M) splitLeft = M.one := by
  change value (erased M) splitLW.word = _
  rw [witness_actual]
  simp only [splitLW, actual, erased_zero, comm_one_left]
  rfl

private theorem factorOne_erases (M : Model 4 A) : value (erased M) factorOne = M.one := by
  change value (erased M) factorOneW.word = _
  rw [witness_actual]
  simp only [factorOneW, actual, erased_zero, comm_one_left]
  rfl

private theorem factorTwo_erases (M : Model 4 A) : value (erased M) factorTwo = M.one := by
  change value (erased M) factorTwoW.word = _
  rw [witness_actual]
  simp only [factorTwoW, actual, erased_zero, comm_one_left]
  rfl

private theorem pair_erases (M : Model 4 A) :
    value (erased M) (factorOne ++ factorTwo) = M.one ∧
      value (erased M) (factorTwo ++ factorOne) = M.one := by
  constructor <;> rw [value_append, factorOne_erases, factorTwo_erases] <;> exact M.oneMul _

/-- The ordinary endpoint-102 identity on an adjacent marking. -/
theorem transport (M : Model 4 A)
    (htx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hty : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) :
    let t := M.gen 0
    let x := M.gen 1
    let y := M.gen 2
    let d := M.gen 3
    let G := M.groupLaws
    G.comm t (G.comm (G.comm x d) y) = G.comm (G.comm (G.comm t d) x) y := by
  have h := (FirstConjugatorTrace.endpoints M htx hty).1
  dsimp only at h
  rw [twisted_value M (transportL_erases M), twisted_value M (transportR_erases M)] at h
  change value M transportLW.word = value M transportRW.word at h
  simpa only [witness_actual, actual, transportLW, transportRW] using h

/-- The adjacent decomposition and commutation of its two factors. -/
theorem split_coefficient (M : Model 4 A)
    (htx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hty : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) :
    let t := M.gen 0
    let x := M.gen 1
    let y := M.gen 2
    let d := M.gen 3
    let G := M.groupLaws
    let f := G.comm (G.comm (G.comm t d) y) x
    let g := G.comm (G.comm t (G.comm x d)) y
    G.comm t (G.comm (G.comm x y) d) = M.mul f g ∧ G.Commutes f g := by
  have h := FirstConjugatorTrace.endpoints M htx hty
  have hp := pair_erases M
  have h₁ := h.2.1
  have h₂ := h.2.2
  dsimp only at h₁ h₂
  rw [twisted_value M (splitL_erases M), twisted_value M hp.1, value_append] at h₁
  rw [twisted_value M hp.1, twisted_value M hp.2, value_append, value_append] at h₂
  change value M splitLW.word = M.mul (value M factorOneW.word) (value M factorTwoW.word) at h₁
  change M.mul (value M factorOneW.word) (value M factorTwoW.word) =
    M.mul (value M factorTwoW.word) (value M factorOneW.word) at h₂
  constructor
  · simpa only [witness_actual, actual, splitLW, factorOneW, factorTwoW] using h₁
  · exact (by
      simpa only [witness_actual, actual, factorOneW, factorTwoW] using h₂)

/-- The same adjacent calculation for arbitrary square-one elements. -/
theorem split_of_square_one (M : Model n A) (t x y d : A)
    (ht : square M.mul t = M.one) (hx : square M.mul x = M.one)
    (hy : square M.mul y = M.one) (hd : square M.mul d = M.one)
    (htx : M.groupLaws.Commutes t x) (hty : M.groupLaws.Commutes t y) :
    let G := M.groupLaws
    let f := G.comm (G.comm (G.comm t d) y) x
    let g := G.comm (G.comm t (G.comm x d)) y
    G.comm t (G.comm (G.comm x y) d) = M.mul f g ∧ G.Commutes f g := by
  let marks : Fin 4 → A := fun i =>
    if i = 0 then t else if i = 1 then x else if i = 2 then y else d
  have sq (i : Fin 4) : square M.mul (marks i) = M.one := by
    unfold marks
    split <;> first | exact ht | skip
    split <;> first | exact hx | skip
    split <;> first | exact hy | exact hd
  let N := M.rename marks sq
  exact split_coefficient N htx hty

end UniversalInvolutionGroup.FirstConjugator
