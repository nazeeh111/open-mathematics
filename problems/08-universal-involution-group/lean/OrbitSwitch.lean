import ElementaryOrbit

/-!
Let Y,C be commuting square-one elements in an elementary abelian
subgroup E. Let [Y,A] and [C,A] also belong to E, and let D be another
square-one element. Write B = ⟨D^E⟩ and X = ⟨A^B⟩. Both are elementary
abelian. For W = [Y,D,A], the conjugate W^C has the form x b with
x in X and b = [[Y,D]^C,[C,A]] in B. This proves the two vanishing
identities without a polycyclic quotient computation.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

theorem orbit_shift {E : A → Prop} (he : G.Elementary E) {d : A}
    (hb : G.Elementary (G.Orbit E d)) {e : A} (h : E e) {b : A} (h' : G.Orbit E d b) :
    G.Orbit E d (G.comm b e) := hb.mul (hb.inv h') (G.orbit_stable he h' h)

theorem comm_conj_right (a c : A) : G.conj a c = a * G.comm a c := by
  change G.conj a c = a * G.inv a * G.conj a c
  rw [← G.assoc, G.mulInv, G.oneMul]

theorem orbit_switch {E : A → Prop} (he : G.Elementary E) {d : A}
    (hb : G.Elementary (G.Orbit E d)) {a : A}
    (hx : G.Elementary (G.Orbit (G.Orbit E d) a))
    {c q : A} (hc : E c) (hq : E q) (ha : G.conj a c = a*q) (haq : G.Commutes a q)
    {b : A} (h : G.Orbit E d b) :
    G.Factors (G.Orbit (G.Orbit E d) a) (G.conj (G.comm b a) c)
      (G.comm (G.conj b c) q) := by
  rw [G.conjugate_comm, ha, G.comm_mul_right, G.conjugate_comm, G.conjugate_fixed haq]
  have bc := G.orbit_stable he h hc
  exact G.factor_reverse hb (G.orbit_shift he hb hq bc)
    (G.orbit_comm hb hx (G.orbit_stable he bc hq))

theorem orbit_vanish {E : A → Prop} (he : G.Elementary E) {d : A}
    (hb : G.Elementary (G.Orbit E d)) {a : A}
    (hx : G.Elementary (G.Orbit (G.Orbit E d) a))
    {c q : A} (hc : E c) (hq : E q) (ha : G.conj a c = a*q) (haq : G.Commutes a q)
    {b : A} (h : G.Orbit E d b) :
    G.comm (G.comm (G.comm (G.comm b a) d) c) a = G.one ∧
    G.comm (G.comm (G.comm (G.comm b a) c) d) a = G.one ∧
    G.comm (G.comm (G.comm b a) c) a = G.comm (G.comm (G.conj b c) q) a := by
  have sw := G.orbit_switch he hb hx hc hq ha haq h
  have tail := G.orbit_shift he hb hq (G.orbit_stable he h hc)
  have left := G.factor_left hx (hx.inv (G.orbit_comm hb hx h)) sw
  have hd := G.orbit_self he d
  have ha' := G.orbit_self hb a
  have hc' := G.orbit_stable he hd hc
  refine ⟨?_, ?_, G.factor_observe hb hx left⟩
  · apply G.comm_eq_one_iff.mpr
    change G.Commutes (G.inv (G.comm (G.comm b a) d) * G.conj (G.comm (G.comm b a) d) c) a
    rw [G.conjugate_comm]
    have orig : G.Orbit (G.Orbit E d) a (G.comm (G.comm b a) d) :=
      hx.mul (hx.inv (G.orbit_comm hb hx h)) (G.orbit_stable hb (G.orbit_comm hb hx h) hd)
    exact hx.comm (hx.mul (hx.inv orig) (G.factor_comm hb hx sw tail hc')) ha'
  · exact G.comm_eq_one_iff.mpr (hx.comm (G.factor_comm hb hx left tail hd) ha')

end UniversalInvolutionGroup.GroupLaws

namespace UniversalInvolutionGroup.Model

variable (M : Model k A)

theorem sq_symm {x y : A} (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    M.groupLaws.comm x y = M.groupLaws.comm y x := by
  rw [M.groupLaws.comm_flip]
  exact M.groupLaws.inverse_unique (M.comm_square_mem hy hx)

theorem sq_comm_left {x y : A} (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    M.groupLaws.Commutes x (M.groupLaws.comm x y) :=
  M.groupLaws.commutes_mul (M.groupLaws.commutes_inv rfl)
    (M.commutes_self_conj_of_square_one hx hy)

theorem sq_comm_right {x y : A} (hx : square M.mul x = M.one) (hy : square M.mul y = M.one) :
    M.groupLaws.Commutes y (M.groupLaws.comm x y) := by
  rw [M.sq_symm hx hy]
  exact M.sq_comm_left hy hx

end UniversalInvolutionGroup.Model
