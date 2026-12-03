import FirstConjugator
import FirstConjugatorGroup
import FirstConjugatorJacobi

namespace UniversalInvolutionGroup.FirstConjugatorP

open FirstConjugatorJacobi (comm_square_one comm_symm comm_centralizes_left comm_centralizes_right)

/-- The first conjugator equation before expansion into its two coefficient factors. -/
theorem comm_conjugate_eq_comm_p (M : Model 4 A) :
    let G := M.groupLaws
    let a := M.gen 0
    let b := M.gen 1
    let c := M.gen 2
    let d := M.gen 3
    let X := G.comm a b
    let Y := G.comm X c
    let D := G.comm X d
    let t := G.comm Y d
    let s := G.comm t a
    let P := G.comm Y D
    G.comm s (G.conj a b) = G.comm P a := by
  let G := M.groupLaws
  let a := M.gen 0
  let b := M.gen 1
  let c := M.gen 2
  let d := M.gen 3
  let X := G.comm a b
  let Y := G.comm X c
  let D := G.comm X d
  let t := G.comm Y d
  let s := G.comm t a
  let P := G.comm Y D
  change G.comm s (G.conj a b) = G.comm P a
  have ha := M.genSq 0
  have hb := M.genSq 1
  have hc := M.genSq 2
  have hd := M.genSq 3
  have hX := comm_square_one M a b ha hb
  have hY := comm_square_one M X c hX hc
  have hD := comm_square_one M X d hX hd
  have ht := comm_square_one M Y d hY hd
  have hs := comm_square_one M t a ht ha
  have hsa : G.Commutes s a := comm_centralizes_right M t a ht ha
  have hXY : G.Commutes X Y := (comm_centralizes_left M X c hX hc).symm
  have hXa : G.Commutes X a := comm_centralizes_left M a b ha hb
  let N := M.rename (fun i : Fin 4 =>
    if i = 0 then X else if i = 1 then Y else if i = 2 then a else d) (by
      intro i
      change square M.mul (if i = 0 then X else if i = 1 then Y else if i = 2 then a else d) = M.one
      split
      · exact hX
      · split
        · exact hY
        · split
          · exact ha
          · exact hd)
  have htransport : G.comm X s = G.comm (G.comm D Y) a :=
    FirstConjugator.transport N hXY hXa
  calc
    G.comm s (G.conj a b) = G.comm s X :=
      G.comm_conj_eq_comm_bracket s a b hsa
    _ = G.comm X s := comm_symm M s X hs hX
    _ = G.comm (G.comm D Y) a := htransport
    _ = G.comm P a := congrArg (fun z => G.comm z a) (comm_symm M D Y hD hY)

end UniversalInvolutionGroup.FirstConjugatorP
