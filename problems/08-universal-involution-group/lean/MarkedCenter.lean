import Residual

namespace UniversalInvolutionGroup

/-- Centrality in a surjective image can be checked on the marking.
The image only needs group laws. -/
theorem center_of_marked_commutators (G : GroupLaws A) (f : Universal n → A)
    (onto : ∀ y, ∃ x, f x = y)
    (mapOne : f one = G.one)
    (mapMul : ∀ x y, f (mul x y) = G.mul (f x) (f y))
    (mapInv : ∀ x, f (inv x) = G.inv (f x))
    (z : A) (marks : ∀ i, G.comm z (f (gen i)) = G.one) :
    ∀ y, G.Commutes z y := by
  intro y
  obtain ⟨x, rfl⟩ := onto y
  refine Quotient.inductionOn x ?_
  intro t
  change G.Commutes z (f (mk t))
  induction t with
  | one =>
    change G.Commutes z (f one)
    rw [mapOne]
    exact (G.mulOne z).trans (G.oneMul z).symm
  | gen i => exact G.comm_eq_one_iff.mp (marks i)
  | mul a b ha hb =>
    change G.Commutes z (f (mul (mk a) (mk b)))
    rw [mapMul]
    exact G.commutes_mul ha hb
  | inv a ha =>
    change G.Commutes z (f (inv (mk a)))
    rw [mapInv]
    exact G.commutes_inv ha

end UniversalInvolutionGroup
