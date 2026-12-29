import RelationTransfer
import Coordinate
import Selected

/-!
# The characteristic-five list theorem

The relation space is the quotient of the label space by evaluations of
linear functionals on the original vectors. In positive dimension choose
coordinates so that dropping the last coordinate removes the deficiency.
Apply the coefficient selection theorem and transfer the result back to
the original product. A zero-dimensional quotient needs no labels.
-/

namespace AJT.Graded
open AJT.DualCount AJT.WangYang Module MvPolynomial
open scoped Classical

attribute [local instance] AJT.WangYang.primeFive
private abbrev K := ZMod 5

/-- A finite list of nonzero vectors with at most twice the dimension
plus one labels in each subspace has nonzero product modulo fifth powers. -/
theorem listTheorem {I J : Type} [Fintype I] [Fintype J]
    (M : J → I → ZMod 5) (hn : ∀ j, M j ≠ 0) (hd : SurplusLE (ZMod 5) M 1) :
    ¬ Killed 5 (∏ j, lin (M j)) := by
  let C := evalSpace K M
  cases hr : finrank K ((J → K) ⧸ C) with
  | zero =>
    let e := (finBasis K ((J → K) ⧸ C)).equivFun
    refine quotient_transfer M e ∅ ?_
    have hf : fours (Fin (finrank K ((J → K) ⧸ C))) = 0 := by
      apply Finsupp.ext
      intro i
      exact (Nat.not_lt_zero i.val (i.isLt.trans_le hr.le)).elim
    simp [hf]
  | succ n =>
    have hE (U : Submodule K ((J → K) ⧸ C)) :
        2 * (n+1 - finrank K U) ≤ outside (images C.mkQ) U + 1 := by
      have hu : 2 * (finrank K ((J → K) ⧸ C) - finrank K U) ≤
          outside (images C.mkQ) U + 1 := (quotient_bounds M hn hd U).1
      rw [hr] at hu
      exact hu
    obtain ⟨e, hp⟩ := coordinate hr (images C.mkQ) hE
    let B := e.toLinearMap.comp C.mkQ
    have hk : C ≤ LinearMap.ker B := by
      intro x hx
      change e (C.mkQ x) = 0
      rw [map_eq_zero_iff e e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
    have hb := image_bounds M B (e.surjective.comp C.mkQ_surjective) hk hn hd
    obtain ⟨s, hs⟩ := selected (images B)
      (by simpa only [finrank_pi, Fintype.card_fin] using hb) hp
    exact quotient_transfer M e s hs

#print axioms listTheorem
end AJT.Graded
