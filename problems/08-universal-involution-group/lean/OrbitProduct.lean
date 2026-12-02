import Residual

namespace UniversalInvolutionGroup.GroupLaws

/-- Expand the first obstruction as four conjugates of one square-one element. -/
theorem orbit_product (G : GroupLaws A) (q b c : A) (hb : square G.mul b = G.one) :
    G.comm (G.comm q b) c =
      G.mul (G.mul b (G.conj b q)) (G.mul (G.conj b (G.mul q c)) (G.conj b c)) := by
  have ib : G.inv b = b := G.inverse_unique hb
  have iq : G.inv (G.conj b q) = G.conj b q := G.inverse_unique (G.conj_square_one hb q)
  have h : G.comm q b = G.mul (G.conj b q) b := by
    unfold comm conj
    rw [ib]
    simp only [G.assoc]
  rw [h]
  change G.mul (G.inv (G.mul (G.conj b q) b)) (G.conj (G.mul (G.conj b q) b) c) = _
  rw [G.inv_mul, ib, iq, G.conj_mul, G.conj_comp]

end UniversalInvolutionGroup.GroupLaws
