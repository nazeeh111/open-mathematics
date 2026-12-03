import RankThreeUpper
import AdjacentCentralizer

namespace UniversalInvolutionGroup.FirstConjugatorJacobi
open CayleyRelators
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def p : Witness 3 := .comm (.mark 0) (.mark 1)
private def q : Witness 3 := .comm (.mark 0) (.mark 2)
private def r : Witness 3 := .comm (.mark 1) (.mark 2)
private def t1 : Witness 3 := .comm p (.mark 2)
private def t2 : Witness 3 := .comm r (.mark 0)
private def t3 : Witness 3 := .comm (.comm (.mark 2) (.mark 0)) (.mark 1)
private def c1 : Witness 3 := .comm p q
private def c2 : Witness 3 := .comm p r
private def c3 : Witness 3 := .comm q r

private theorem mark_value (M : Model n A) (i : Fin n) : value M [i] = M.gen i :=
  M.oneMul _

/-- The unconditional cyclic Jacobi correction has all three pair-of-pairs. -/
theorem cyclic_correction (M : Model 3 A) :
    M.mul (M.groupLaws.comm (M.groupLaws.comm (M.gen 0) (M.gen 1)) (M.gen 2))
      (M.mul (M.groupLaws.comm (M.groupLaws.comm (M.gen 1) (M.gen 2)) (M.gen 0))
        (M.groupLaws.comm (M.groupLaws.comm (M.gen 2) (M.gen 0)) (M.gen 1))) =
    M.mul (M.groupLaws.comm (M.groupLaws.comm (M.gen 0) (M.gen 1))
        (M.groupLaws.comm (M.gen 0) (M.gen 2)))
      (M.mul (M.groupLaws.comm (M.groupLaws.comm (M.gen 0) (M.gen 1))
          (M.groupLaws.comm (M.gen 1) (M.gen 2)))
        (M.groupLaws.comm (M.groupLaws.comm (M.gen 0) (M.gen 2))
          (M.groupLaws.comm (M.gen 1) (M.gen 2)))) := by
  have h := RankThreeUpper.word_eq M (t1.word ++ (t2.word ++ t3.word))
    (c1.word ++ (c2.word ++ c3.word)) (by decide +kernel)
  change value M (t1.word ++ (t2.word ++ t3.word)) =
    value M (c1.word ++ (c2.word ++ c3.word)) at h
  rw [value_append M t1.word (t2.word ++ t3.word), value_append M t2.word t3.word,
    value_append M c1.word (c2.word ++ c3.word), value_append M c2.word c3.word] at h
  simp only [t1, t2, t3, c1, c2, c3, p, q, r, Witness.value_comm] at h
  simpa only [Witness.word, mark_value] using h

private def triple (M : Model n A) (x y z : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one)
    (hz : square M.mul z = M.one) : Model 3 A :=
  M.rename (fun i => if i = 0 then x else if i = 1 then y else z) (by
    intro i
    change square M.mul (if i = 0 then x else if i = 1 then y else z) = M.one
    split
    · exact hx
    · split
      · exact hy
      · exact hz)

theorem comm_square_one (M : Model n A) (x y : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    square M.mul (M.groupLaws.comm x y) = M.one :=
  (M.groupLaws.fourth_product_eq_comm_square hx hy).symm.trans (M.pair x y hx hy)

theorem comm_symm (M : Model n A) (x y : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    M.groupLaws.comm x y = M.groupLaws.comm y x := by
  let N := triple M x y x hx hy hx
  have h := RankThreeUpper.word_eq N p.word
    (Witness.comm (.mark 1) (.mark 0)).word (by decide +kernel)
  change value N p.word = value N (Witness.comm (.mark 1) (.mark 0)).word at h
  simp only [p, Witness.value_comm] at h
  simpa only [Witness.word, mark_value] using h

theorem comm_centralizes_left (M : Model n A) (x y : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    M.groupLaws.Commutes (M.groupLaws.comm x y) x := by
  let N := triple M x y x hx hy hx
  have h := RankThreeUpper.word_eq N (p.word ++ [0]) ([0] ++ p.word) (by decide +kernel)
  change value N (p.word ++ [0]) = value N ([0] ++ p.word) at h
  rw [value_append N p.word [0], value_append N [0] p.word] at h
  simp only [p, Witness.value_comm] at h
  simpa only [Witness.word, mark_value, GroupLaws.Commutes, Model.groupLaws] using h

theorem comm_centralizes_right (M : Model n A) (x y : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    M.groupLaws.Commutes (M.groupLaws.comm x y) y := by
  rw [comm_symm M x y hx hy]
  exact comm_centralizes_left M y x hy hx

/-- Cyclic Jacobi is exact when the three pair commutators commute. -/
theorem jacobi_product (M : Model n A) (x y z : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one)
    (hz : square M.mul z = M.one)
    (hpq : M.groupLaws.Commutes (M.groupLaws.comm x y) (M.groupLaws.comm x z))
    (hpr : M.groupLaws.Commutes (M.groupLaws.comm x y) (M.groupLaws.comm y z))
    (hqr : M.groupLaws.Commutes (M.groupLaws.comm x z) (M.groupLaws.comm y z)) :
    M.mul (M.groupLaws.comm (M.groupLaws.comm x y) z)
      (M.mul (M.groupLaws.comm (M.groupLaws.comm y z) x)
        (M.groupLaws.comm (M.groupLaws.comm z x) y)) = M.one := by
  have h := cyclic_correction (triple M x y z hx hy hz)
  change M.mul (M.groupLaws.comm (M.groupLaws.comm x y) z)
      (M.mul (M.groupLaws.comm (M.groupLaws.comm y z) x)
        (M.groupLaws.comm (M.groupLaws.comm z x) y)) =
    M.mul (M.groupLaws.comm (M.groupLaws.comm x y) (M.groupLaws.comm x z))
      (M.mul (M.groupLaws.comm (M.groupLaws.comm x y) (M.groupLaws.comm y z))
        (M.groupLaws.comm (M.groupLaws.comm x z) (M.groupLaws.comm y z))) at h
  rw [M.groupLaws.comm_eq_one_iff.mpr hpq,
    M.groupLaws.comm_eq_one_iff.mpr hpr,
    M.groupLaws.comm_eq_one_iff.mpr hqr] at h
  simpa only [Model.groupLaws, M.oneMul] using h

/-- Each pair-of-pairs centralizes the entire marked triple. -/
theorem pair_pair_centralizes_marks (M : Model 3 A) (i : Fin 3) :
    M.groupLaws.Commutes
      (M.groupLaws.comm (M.groupLaws.comm (M.gen 0) (M.gen 1))
        (M.groupLaws.comm (M.gen 0) (M.gen 2))) (M.gen i) := by
  have hc : ∀ j : Fin 3, RankThreeUpper.follow 0 (c1.word ++ [j]) =
      RankThreeUpper.follow 0 ([j] ++ c1.word) := by decide +kernel
  have h := RankThreeUpper.word_eq M (c1.word ++ [i]) ([i] ++ c1.word) (hc i)
  change value M (c1.word ++ [i]) = value M ([i] ++ c1.word) at h
  rw [value_append M c1.word [i], value_append M [i] c1.word] at h
  simp only [c1, p, q, Witness.value_comm] at h
  simpa only [Witness.word, mark_value, GroupLaws.Commutes, Model.groupLaws] using h

/-- Generic specialization of pair-of-pairs centrality. -/
theorem pair_pair_centralizes (M : Model n A) (x y z : A)
    (hx : square M.mul x = M.one) (hy : square M.mul y = M.one)
    (hz : square M.mul z = M.one) :
    let p := M.groupLaws.comm (M.groupLaws.comm x y) (M.groupLaws.comm x z)
    M.groupLaws.Commutes p x ∧ M.groupLaws.Commutes p y ∧ M.groupLaws.Commutes p z := by
  exact ⟨pair_pair_centralizes_marks (triple M x y z hx hy hz) 0,
    pair_pair_centralizes_marks (triple M x y z hx hy hz) 1,
    pair_pair_centralizes_marks (triple M x y z hx hy hz) 2⟩

private theorem one_commutes (M : Model n A) (x : A) :
    M.groupLaws.Commutes M.one x := by
  change M.mul M.one x = M.mul x M.one
  rw [M.oneMul, M.mulOne]

private theorem one_comm (M : Model n A) (x : A) :
    M.groupLaws.comm M.one x = M.one :=
  M.groupLaws.comm_eq_one_iff.mpr (one_commutes M x)

/-- Exact Hall--Witt rotation in the commuting-endpoint triple. -/
theorem rotation (M : Model n A) (u h v : A)
    (hu : square M.mul u = M.one) (hh : square M.mul h = M.one)
    (hv : square M.mul v = M.one) (huv : M.groupLaws.Commutes u v) :
    M.groupLaws.comm (M.groupLaws.comm u h) v =
      M.groupLaws.comm u (M.groupLaws.comm h v) := by
  have huv0 : M.groupLaws.comm u v = M.one := M.groupLaws.comm_eq_one_iff.mpr huv
  have hvu0 : M.groupLaws.comm v u = M.one := M.groupLaws.comm_eq_one_iff.mpr huv.symm
  have hpq : M.groupLaws.Commutes (M.groupLaws.comm u h) (M.groupLaws.comm u v) := by
    rw [huv0]
    exact (one_commutes M _).symm
  have hpr := M.commutators_commute_of_commuting_square_one hh hu hv huv
  rw [comm_symm M h u hh hu] at hpr
  have hqr : M.groupLaws.Commutes (M.groupLaws.comm u v) (M.groupLaws.comm h v) := by
    rw [huv0]
    exact one_commutes M _
  have hp := jacobi_product M u h v hu hh hv hpq hpr hqr
  rw [hvu0, one_comm M h] at hp
  change M.mul _ (M.mul _ M.one) = M.one at hp
  rw [M.mulOne] at hp
  rw [comm_symm M (M.groupLaws.comm h v) u (comm_square_one M h v hh hv) hu] at hp
  have hs := comm_square_one M (M.groupLaws.comm u h) v
    (comm_square_one M u h hu hh) hv
  exact (M.groupLaws.inverse_unique hs).symm.trans (M.groupLaws.inverse_unique hp)

/-- In a commuting-pair triple, [t,b,a] also centralizes b. -/
theorem one_edge_triple_centralizes (M : Model n A) (t a b : A)
    (ht : square M.mul t = M.one) (ha : square M.mul a = M.one)
    (hb : square M.mul b = M.one) (hta : M.groupLaws.Commutes t a) :
    M.groupLaws.Commutes (M.groupLaws.comm (M.groupLaws.comm t b) a) b := by
  apply M.groupLaws.comm_eq_one_iff.mp
  rw [rotation M (M.groupLaws.comm t b) a b (comm_square_one M t b ht hb) ha hb
    (comm_centralizes_right M t b ht hb)]
  have hc := M.commutators_commute_of_commuting_square_one hb ht ha hta
  rw [comm_symm M b t hb ht, comm_symm M b a hb ha] at hc
  exact M.groupLaws.comm_eq_one_iff.mpr hc

/-- Equivalent centralizer form with the inner two-mark commutator. -/
theorem one_edge_inner_centralizes (M : Model n A) (t a b : A)
    (ht : square M.mul t = M.one) (ha : square M.mul a = M.one)
    (hb : square M.mul b = M.one) (hta : M.groupLaws.Commutes t a) :
    M.groupLaws.Commutes (M.groupLaws.comm t (M.groupLaws.comm a b)) b := by
  rw [← comm_symm M b a hb ha, ← rotation M t b a ht hb ha hta]
  exact one_edge_triple_centralizes M t a b ht ha hb hta

end UniversalInvolutionGroup.FirstConjugatorJacobi
