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

/-- When q commutes with v, the lifted commutator can be written with two
weight-seven inputs in the application to the marked right factor. -/
theorem comm_conj_eq_comm_bracket (G : GroupLaws A) (q v b : A)
    (h : G.Commutes q v) :
    G.comm q (G.conj v b) = G.comm q (G.comm v b) := by
  have hq : G.conj q v = q := by
    unfold conj
    unfold Commutes at h
    rw [h, ← G.assoc, G.invMul, G.oneMul]
  have hv : G.mul v (G.comm v b) = G.conj v b := by
    unfold comm conj
    rw [← G.assoc, G.mulInv, G.oneMul]
  change G.mul (G.inv q) (G.conj q (G.conj v b)) =
    G.mul (G.inv q) (G.conj q (G.comm v b))
  rw [← hv, ← G.conj_comp, hq]

end UniversalInvolutionGroup.GroupLaws
