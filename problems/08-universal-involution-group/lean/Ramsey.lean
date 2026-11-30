import Residual

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)

local infixr:70 " * " => G.mul

private theorem mul_comm_eq_conj (x g : A) :
    x * G.comm x g = G.conj x g := by
  unfold comm conj
  rw [← G.assoc x, G.mulInv, G.oneMul]

private theorem comm_eq_of_shift {x g c : A} (h : G.conj x g = x * c) :
    G.comm x g = c := by
  have hh := congrArg (G.mul (G.inv x)) ((G.mul_comm_eq_conj x g).trans h)
  simpa only [← G.assoc (G.inv x) x, G.invMul, G.oneMul] using hh

private theorem commutes_of_fixed {x g : A} (h : G.conj x g = x) :
    G.Commutes x g := by
  apply G.comm_eq_one_iff.mp
  apply G.comm_eq_of_shift
  exact h.trans (G.mulOne x).symm

/-- Two factors with the same central square-one shift cancel that shift. -/
private theorem fixed_double_shift {a b g c : A} (ha : G.comm a g = c)
    (hb : G.comm b g = c) (hc : G.Commutes c b) (hs : square G.mul c = G.one) :
    G.conj (a * b) g = a * b := by
  have hcc : c * c = G.one := hs
  unfold Commutes at hc
  rw [G.conj_mul, ← G.mul_comm_eq_conj a g, ← G.mul_comm_eq_conj b g, ha, hb]
  calc
    (a * c) * (b * c) = a * (c * b) * c := by simp only [G.assoc]
    _ = a * (b * c) * c := by rw [hc]
    _ = (a * b) * (c * c) := by simp only [G.assoc]
    _ = a * b := by rw [hcc, G.mulOne]

private theorem conj_self (x : A) : G.conj x x = x := by
  unfold conj
  rw [← G.assoc, G.invMul, G.oneMul]

private theorem product_left_shift {u v g c : A}
    (hu : G.conj u g = u * c) (hv : G.conj v g = v) (hc : G.Commutes c v) :
    G.conj (u * v) g = (u * v) * c := by
  unfold Commutes at hc
  rw [G.conj_mul, hu, hv, G.assoc u c, hc, G.assoc u v]

private theorem product_right_shift {u v g c : A}
    (hu : G.conj u g = u) (hv : G.conj v g = v * c) :
    G.conj (u * v) g = (u * v) * c := by
  rw [G.conj_mul, hu, hv, G.assoc u v]

/-- The product of four square-one vertices with a common commuting
square-one bracket has square one, centralizes an outside vertex with
that bracket, and has that bracket with every inside vertex. -/
theorem four_vertices_common_bracket (v : Fin 4 → A) (c : A)
    (hv : ∀ i, square G.mul (v i) = G.one)
    (hc : ∀ i, G.Commutes c (v i)) (hs : square G.mul c = G.one)
    (hp : ∀ i j, i ≠ j → G.comm (v i) (v j) = c) :
    let p := (v 0 * v 1) * (v 2 * v 3)
    square G.mul p = G.one ∧
      (∀ g, (∀ i, G.comm (v i) g = c) → G.Commutes p g) ∧
      ∀ i, G.comm p (v i) = c := by
  dsimp
  have f2 := G.fixed_double_shift (hp 0 2 (by decide)) (hp 1 2 (by decide)) (hc 1) hs
  have f3 := G.fixed_double_shift (hp 0 3 (by decide)) (hp 1 3 (by decide)) (hc 1) hs
  have hpair := G.commutes_mul (G.commutes_of_fixed f2) (G.commutes_of_fixed f3)
  refine ⟨?_, ?_, ?_⟩
  · have h01 := (G.comm_eq_square (hv 0) (hv 1)).symm.trans (hp 0 1 (by decide))
    have h23 := (G.comm_eq_square (hv 2) (hv 3)).symm.trans (hp 2 3 (by decide))
    rw [G.square_mul_of_commutes hpair, h01, h23]
    exact hs
  · intro g hg
    apply G.commutes_of_fixed
    rw [G.conj_mul, G.fixed_double_shift (hg 0) (hg 1) (hc 1) hs,
      G.fixed_double_shift (hg 2) (hg 3) (hc 3) hs]
  · intro i
    apply G.comm_eq_of_shift
    have shift (j k : Fin 4) (hne : j ≠ k) : G.conj (v j) (v k) = v j * c := by
      rw [← G.mul_comm_eq_conj, hp j k hne]
    have fixed (j k l : Fin 4) (hjl : j ≠ l) (hkl : k ≠ l) :
        G.conj (v j * v k) (v l) = v j * v k :=
      G.fixed_double_shift (hp j l hjl) (hp k l hkl) (hc k) hs
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · exact G.product_left_shift
        (G.product_right_shift (G.conj_self _) (shift 1 0 (by decide)))
        (fixed 2 3 0 (by decide) (by decide)) (G.commutes_mul (hc 2) (hc 3))
    · exact G.product_left_shift
        (G.product_left_shift (shift 0 1 (by decide)) (G.conj_self _) (hc 1))
        (fixed 2 3 1 (by decide) (by decide)) (G.commutes_mul (hc 2) (hc 3))
    · exact G.product_right_shift
        (fixed 0 1 2 (by decide) (by decide))
        (G.product_right_shift (G.conj_self _) (shift 3 2 (by decide)))
    · exact G.product_right_shift
        (fixed 0 1 3 (by decide) (by decide))
        (G.product_left_shift (shift 2 3 (by decide)) (G.conj_self _) (hc 3))

end UniversalInvolutionGroup.GroupLaws
