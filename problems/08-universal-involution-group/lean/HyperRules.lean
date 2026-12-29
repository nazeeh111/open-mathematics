import GuardRules

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

theorem hall_witt (x y z : A) :
    G.conj (G.comm (G.comm x (G.inv y)) z) y *
    G.conj (G.comm (G.comm y (G.inv z)) x) z *
    G.conj (G.comm (G.comm z (G.inv x)) y) x = G.one := by
  have can (a b : A) : a * G.inv a * b = b := by rw [← G.assoc, G.mulInv, G.oneMul]
  have can' (a b : A) : G.inv a * a * b = b := by rw [← G.assoc, G.invMul, G.oneMul]
  simp only [conj, comm, G.inv_mul, G.inv_inv, G.assoc, can, can', G.mulInv, G.invMul, G.mulOne]

theorem hyper_hall {x y z : A} (hx : square G.mul x = G.one) (hy : square G.mul y = G.one)
    (hz : square G.mul z = G.one) (h : G.Hyper (G.comm (G.comm x y) z))
    (k : G.Hyper (G.comm (G.comm y z) x)) : G.Hyper (G.comm (G.comm z x) y) := by
  have hw := G.hall_witt x y z
  rw [G.inverse_unique (x := x) (y := x) hx, G.inverse_unique (x := y) (y := y) hy,
    G.inverse_unique (x := z) (y := z) hz, ← G.assoc] at hw
  have hh := G.hyper_inv (G.hyper_mul (G.hyper_conjugate h y) (G.hyper_conjugate k z))
  rw [G.inverse_unique hw] at hh
  have ht := G.hyper_conjugate hh (G.inv x)
  rw [G.conj_comp, G.mulInv, G.conjugate_fixed ((G.mulOne _).trans (G.oneMul _).symm)] at ht
  exact ht

end UniversalInvolutionGroup.GroupLaws

namespace UniversalInvolutionGroup.ColourDescent.Atom

local infixl:65 " ⋆ " => k

def H (x : Atom) : Prop := U.Hyper x.val

def Covers (a b c d : Atom) : Prop :=
  ∀ x : Atom, H (x ⋆ a) → H (x ⋆ b) → H (x ⋆ c) → H (x ⋆ d) → H x

theorem marks_cover : Covers (mark 0) (mark 1) (mark 2) (mark 3) := by
  intro x ha hb hc hd
  apply hyper_marked
  intro i
  match i with
  | 0 => exact ha
  | 1 => exact hb
  | 2 => exact hc
  | 3 => exact hd

theorem hz : H e := U.hyper_one

theorem child (x y : Atom) (h : H x) : H (x ⋆ y) := U.hyper_comm h y.val

theorem hall (x y z : Atom) (h : H (x ⋆ y ⋆ z)) (g : H (y ⋆ z ⋆ x)) :
    H (z ⋆ x ⋆ y) := U.hyper_hall (x := x.val) (y := y.val) (z := z.val) x.sq y.sq z.sq h g

theorem lift_eq {x y : Atom} (e : x = y) (h : H x) : H y := e ▸ h

theorem congr {x y u v : Atom} (h : x = u) (g : y = v) : x ⋆ y = u ⋆ v := by
  rw [h,g]

theorem swap_congr {x y u v : Atom} (h : x = u) (g : y = v) : x ⋆ y = v ⋆ u :=
  (congr h g).trans (sym u v)

theorem b₂_base (a b c d : Atom) (h : H (a ⋆ b ⋆ c ⋆ a ⋆ d ⋆ c ⋆ a)) :
    H (a ⋆ b ⋆ c ⋆ d ⋆ a ⋆ c ⋆ a) := by
  have local' := class_two (a ⋆ b ⋆ c) a c d (rep_r _ _)
    (mid (a ⋆ b) a c (rep_l a b)) (fork a (a ⋆ b) c (zero_sym (rep_l a b)))
  exact lift_eq local'.2.2.symm h

end UniversalInvolutionGroup.ColourDescent.Atom
