import FirstConjugatorP
import TripleCenterGuard

namespace UniversalInvolutionGroup.FirstConjugator

open FirstConjugatorJacobi

private theorem shared_guard (M : Model n A) (t x y z : A)
    (ht : square M.mul t = M.one) (hx : square M.mul x = M.one)
    (hy : square M.mul y = M.one) (hz : square M.mul z = M.one)
    (htx : M.groupLaws.Commutes t x) (hty : M.groupLaws.Commutes t y) :
    M.groupLaws.Commutes t (M.groupLaws.comm (M.groupLaws.comm x y) (M.groupLaws.comm x z)) := by
  let N := M.rename (fun i : Fin 4 =>
    if i = 0 then t else if i = 1 then x else if i = 2 then y else z) (by
    intro i
    change square M.mul (if i = 0 then t else if i = 1 then x else if i = 2 then y else z) = M.one
    split
    · exact ht
    · split
      · exact hx
      · split
        · exact hy
        · exact hz)
  exact (TripleCenterGuard.centralizes N htx hty).1

private theorem cyclic_solve (G : GroupLaws A) {x y z : A}
    (hx : square G.mul x = G.one) (hy : square G.mul y = G.one)
    (hz : square G.mul z = G.one)
    (h : G.mul x (G.mul y z) = G.one) : x = G.mul z y := by
  have hi := G.inverse_unique h
  rw [G.inverse_unique hx] at hi
  have hj : G.mul (G.mul y z) (G.mul z y) = G.one := by
    change G.mul y y = G.one at hy
    change G.mul z z = G.one at hz
    rw [G.assoc y, ← G.assoc z, hz, G.oneMul, hy]
  exact (G.inverse_unique (by rw [← hi]; exact hx)).symm.trans (G.inverse_unique hj)

/-- The first conjugator commutator is the stated product in every admissible model. -/
theorem comm_conjugate_eq_coefficients (M : Model 4 A) :
    let G := M.groupLaws
    let a := M.gen 0
    let b := M.gen 1
    let c := M.gen 2
    let d := M.gen 3
    let X := G.comm a b
    let Y := G.comm X c
    let D := G.comm X d
    let U := G.comm Y a
    let V := G.comm D a
    let s := G.comm (G.comm Y d) a
    let B₁ := G.comm (G.comm (G.comm U d) b) a
    let B₄ := G.comm (G.comm (G.comm V c) b) a
    G.comm s (G.conj a b) = M.mul B₁ B₄ := by
  let G := M.groupLaws
  let a := M.gen 0
  let b := M.gen 1
  let c := M.gen 2
  let d := M.gen 3
  let X := G.comm a b
  let Y := G.comm X c
  let D := G.comm X d
  let U := G.comm Y a
  let V := G.comm D a
  let P := G.comm Y D
  let K := G.comm a c
  let J := G.comm a d
  let T := G.comm K J
  let R := G.comm U J
  let S := G.comm V K
  let H := G.comm T X
  let B₁ := G.comm (G.comm (G.comm U d) b) a
  let B₄ := G.comm (G.comm (G.comm V c) b) a
  change G.comm (G.comm (G.comm Y d) a) (G.conj a b) = M.mul B₁ B₄
  rw [FirstConjugatorP.comm_conjugate_eq_comm_p M]
  change G.comm P a = M.mul B₁ B₄
  have ha := M.genSq 0
  have hb := M.genSq 1
  have hc := M.genSq 2
  have hd := M.genSq 3
  let sq := comm_square_one M
  have hx := sq a b ha hb
  have hy := sq X c hx hc
  have hD := sq X d hx hd
  have hk := sq a c ha hc
  have hj := sq a d ha hd
  have hu := sq Y a hy ha
  have hv := sq D a hD ha
  have hp := sq Y D hy hD
  have ht := sq K J hk hj
  have hxa := comm_centralizes_left M a b ha hb
  have hU : U = G.comm X K := by
    change G.comm (G.comm X c) a = G.comm X (G.comm a c)
    rw [rotation M X c a hx hc ha hxa, comm_symm M c a hc ha]
  have hV : V = G.comm X J := by
    change G.comm (G.comm X d) a = G.comm X (G.comm a d)
    rw [rotation M X d a hx hd ha hxa, comm_symm M d a hd ha]
  have ucent : G.Commutes U a ∧ G.Commutes U b ∧ G.Commutes U c := by
    rw [hU]
    exact pair_pair_centralizes M a b c ha hb hc
  have vcent : G.Commutes V a ∧ G.Commutes V b ∧ G.Commutes V d := by
    rw [hV]
    exact pair_pair_centralizes M a b d ha hb hd
  have tcent : G.Commutes T a ∧ G.Commutes T c ∧ G.Commutes T d :=
    pair_pair_centralizes M a c d ha hc hd
  have huv : G.Commutes U V := by
    rw [hV]
    exact shared_guard M U a b d hu ha hb hd ucent.1 ucent.2.1
  have hut : G.Commutes U T :=
    shared_guard M U a c d hu ha hc hd ucent.1 ucent.2.2
  have hvt : G.Commutes V T := by
    change G.Commutes V (G.comm K J)
    rw [comm_symm M K J hk hj]
    exact shared_guard M V a d c hv ha hd hc vcent.1 vcent.2.2
  have hup : G.Commutes U P := by
    apply shared_guard M U X c d hu hx hc hd
    · rw [hU]
      exact comm_centralizes_left M X K hx hk
    · exact ucent.2.2
  have hvp : G.Commutes V P := by
    change G.Commutes V (G.comm Y D)
    rw [comm_symm M Y D hy hD]
    apply shared_guard M V X d c hv hx hd hc
    · rw [hV]
      exact comm_centralizes_left M X J hx hj
    · exact vcent.2.2
  have jac₁ := jacobi_product M Y D a hy hD ha hup.symm hvp.symm huv
  rw [comm_symm M a Y ha hy] at jac₁
  have hpcoeff : G.comm P a = M.mul (G.comm U D) (G.comm V Y) :=
    cyclic_solve G (sq P a hp ha) (sq V Y hv hy) (sq U D hu hD) jac₁
  have jac₂ := jacobi_product M X K J hx hk hj
    (by rwa [← hU, ← hV]) (by rwa [← hU]) (by rwa [← hV])
  rw [comm_symm M J X hj hx, ← hU, ← hV] at jac₂
  have hr : square G.mul R = G.one := sq U J hu hj
  have hs : square G.mul S = G.one := sq V K hv hk
  have hh : square G.mul H = G.one := sq T X ht hx
  have hhrs : H = M.mul R S := by
    change M.mul R (M.mul H S) = M.one at jac₂
    have inv := G.inverse_unique jac₂
    rw [G.inverse_unique hr] at inv
    change R = M.mul H S at inv
    calc
      H = M.mul H (M.mul S S) := by rw [show M.mul S S = M.one from hs, M.mulOne]
      _ = M.mul R S := by rw [← M.assoc, ← inv]
  have hhr : G.Commutes H R := by
    have e := G.inverse_unique (x := H) (y := H) hh
    have eq : M.mul R S = M.mul S R := by
      have ir := G.inverse_unique hr
      have is := G.inverse_unique hs
      have prod := G.inv_mul R S
      change G.inv (M.mul R S) = M.mul (G.inv S) (G.inv R) at prod
      rw [ir, is, ← hhrs, e] at prod
      exact hhrs.symm.trans prod
    change M.mul H R = M.mul R H
    calc
      M.mul H R = M.mul R (M.mul S R) := by rw [hhrs, M.assoc]
      _ = M.mul R H := by rw [← eq, ← hhrs]
  have hhb : G.Commutes H b := by
    exact one_edge_inner_centralizes M T a b ht ha hb tcent.1
  have hq := G.comm_eq_of_commuting_product R S H b hhrs hr hs hh hhr hhb
  have f₁ := split_of_square_one M U a b d hu ha hb hd ucent.1 ucent.2.1
  have f₄ := split_of_square_one M V a b c hv ha hb hc vcent.1 vcent.2.1
  change G.comm U D = M.mul B₁ (G.comm R b) ∧ G.Commutes B₁ (G.comm R b) at f₁
  change G.comm V Y = M.mul B₄ (G.comm S b) ∧ G.Commutes B₄ (G.comm S b) at f₄
  rw [hpcoeff, f₁.1, f₄.1, hq]
  exact G.cancel_common_involution B₁ B₄ _ (sq S b hs hb) f₄.2

end UniversalInvolutionGroup.FirstConjugator
