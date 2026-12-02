import Residual

namespace UniversalInvolutionGroup.GroupLaws

/-- When the product of three square-one elements is one, the third is
the product of the first two and the first two commute. -/
theorem triple_product_one (G : GroupLaws A) {x y z : A}
    (hx : square G.mul x = G.one) (hy : square G.mul y = G.one)
    (hz : square G.mul z = G.one) (h : G.mul (G.mul x y) z = G.one) :
    z = G.mul x y ∧ G.Commutes x y := by
  have heq : G.mul x y = z := by
    have hh := congrArg (fun t => G.mul t z) h
    change G.mul (G.mul (G.mul x y) z) z = G.mul G.one z at hh
    rw [G.assoc, show G.mul z z = G.one from hz, G.mulOne, G.oneMul] at hh
    exact hh
  refine ⟨heq.symm, G.comm_eq_one_iff.mp ?_⟩
  rw [G.comm_eq_square hx hy, heq]
  exact hz

end UniversalInvolutionGroup.GroupLaws
