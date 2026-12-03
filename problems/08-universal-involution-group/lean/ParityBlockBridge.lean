import Residual

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

private theorem fixed_of_commutes {x g : A} (h : G.Commutes x g) : G.conj x g = x := by
  unfold conj Commutes at *
  rw [h, ← G.assoc, G.invMul, G.oneMul]

private theorem mul_comm_eq_conj (x y : A) : x * G.comm x y = G.conj x y := by
  unfold comm conj
  rw [← G.assoc x, G.mulInv, G.oneMul]

private theorem comm_product (a u v : A) :
    G.comm a (u * v) = G.comm a v * G.conj (G.comm a u) v := by
  unfold comm conj
  rw [G.inv_mul]
  simp only [G.assoc]
  rw [← G.assoc v (G.inv v), G.mulInv, G.oneMul, ← G.assoc a (G.inv a), G.mulInv, G.oneMul]

/-- Product witness for a commuting conjugate, using only equations that
descend to any quotient. -/
theorem parity_product_witness (a u v : A)
    (hv : square G.mul v = G.one)
    (hau : G.Commutes a (G.comm a u)) (hav : G.Commutes a (G.comm a v))
    (huv : G.Commutes (G.comm a u) (G.comm a v)) :
    G.Commutes a (G.conj a (u * v)) := by
  have hvfix : G.conj (G.conj a v) v = a := by
    rw [G.conj_comp, show v * v = G.one from hv]
    exact G.fixed_of_commutes ((G.mulOne a).trans (G.oneMul a).symm)
  have hcand : G.Commutes (G.comm a u) (G.conj a v) := by
    rw [← G.mul_comm_eq_conj a v]
    exact G.commutes_mul hau.symm huv
  have hca : G.Commutes a (G.conj (G.comm a u) v) := by
    have h := G.commutes_conj hcand v
    rw [hvfix] at h
    exact h.symm
  rw [← G.mul_comm_eq_conj a (u * v), G.comm_product]
  exact G.commutes_mul rfl (G.commutes_mul hav hca)

/-- The third parity witness gives a commuting conjugate when its three
required pairwise commutations survive in the ambient quotient. -/
theorem parity_commutator_witness (a p q v : A)
    (hv : square G.mul v = G.one)
    (hap : G.Commutes (G.comm a p) (G.comm p q))
    (hpv : G.Commutes (G.comm a p) (G.comm a v))
    (hpqv : G.Commutes (G.comm a (G.conj p q)) (G.comm a v))
    (hau : G.Commutes a (G.comm a (G.comm p q)))
    (hav : G.Commutes a (G.comm a v)) :
    G.Commutes a (G.conj a (G.comm p q * v)) := by
  let u := G.comm p q
  let c := G.comm a u
  let d := G.comm a v
  let e := G.comm a p
  have hprod : G.comm a (G.conj p q) = c * e := by
    rw [← G.mul_comm_eq_conj p q, G.comm_product, G.fixed_of_commutes hap]
  have hc : c = G.comm a (G.conj p q) * G.inv e := by
    rw [hprod, G.assoc, G.mulInv, G.mulOne]
  have hcd : G.Commutes c d := by
    rw [hc]
    exact (G.commutes_mul hpqv.symm (G.commutes_inv hpv.symm)).symm
  exact G.parity_product_witness a u v hv hau hav hcd

/-- Along a commuting conjugation edge with fourth-power-one displacement,
the fourth powers at both ends agree. -/
theorem fourth_conj_eq_of_commuting_displacement (x b : A)
    (hc : G.Commutes x (G.conj x b)) (hd : fourth G.mul (G.comm x b) = G.one) :
    fourth G.mul x = fourth G.mul (G.conj x b) := by
  have hxd : G.Commutes x (G.comm x b) := by
    change x * (G.inv x * G.conj x b) = (G.inv x * G.conj x b) * x
    rw [← G.assoc x, G.mulInv, G.oneMul, G.assoc, ← hc, ← G.assoc, G.invMul, G.oneMul]
  have hs : G.Commutes (square G.mul x) (square G.mul (G.comm x b)) := by
    exact (G.commutes_mul ((G.commutes_mul hxd hxd).symm)
      ((G.commutes_mul hxd hxd).symm)).symm
  rw [← G.mul_comm_eq_conj]
  change fourth G.mul x = square G.mul (square G.mul (x * G.comm x b))
  rw [G.square_mul_of_commutes hxd, G.square_mul_of_commutes hs]
  change fourth G.mul x = fourth G.mul x * fourth G.mul (G.comm x b)
  rw [hd, G.mulOne]

end UniversalInvolutionGroup.GroupLaws
