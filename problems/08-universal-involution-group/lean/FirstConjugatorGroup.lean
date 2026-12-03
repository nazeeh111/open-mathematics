import OrbitProduct

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

/-- Remove a common square-one right factor that commutes with the second left factor. -/
theorem cancel_common_involution (f h g : A)
    (hg : square G.mul g = G.one) (hhg : G.Commutes h g) :
    (f * g) * (h * g) = f * h := by
  unfold Commutes at hhg
  change g * g = G.one at hg
  calc
    (f * g) * (h * g) = f * ((g * h) * g) := by simp only [G.assoc]
    _ = f * ((h * g) * g) := by rw [← hhg]
    _ = f * h := by rw [G.assoc h, hg, G.mulOne]

/-- Square-one factors have the same commutator with b when their product is a
square-one element commuting with the first factor and with b. -/
theorem comm_eq_of_commuting_product (R S H b : A) (hprod : H = R * S)
    (hR : square G.mul R = G.one) (hS : square G.mul S = G.one)
    (hH : square G.mul H = G.one) (hHR : G.Commutes H R)
    (hHb : G.Commutes H b) : G.comm R b = G.comm S b := by
  have hSH : S = R * H := by
    rw [hprod, ← G.assoc]
    change R * R = G.one at hR
    rw [hR, G.oneMul]
  have hHfixed : G.conj H b = H := by
    unfold conj Commutes at *
    rw [hHb, ← G.assoc, G.invMul, G.oneMul]
  have hconj := G.commutes_conj hHR b
  rw [hHfixed] at hconj
  have hSR : G.conj S b = G.conj R b * H := by
    rw [hSH, G.conj_mul, hHfixed]
  have eqR : G.comm R b = R * G.conj R b := by
    unfold comm conj
    rw [G.inverse_unique hR]
  have eqS : G.comm S b = S * G.conj S b := by
    unfold comm conj
    rw [G.inverse_unique hS]
  rw [eqR, eqS, hSR, hSH]
  exact (G.cancel_common_involution R (G.conj R b) H hH hconj.symm).symm

end UniversalInvolutionGroup.GroupLaws
