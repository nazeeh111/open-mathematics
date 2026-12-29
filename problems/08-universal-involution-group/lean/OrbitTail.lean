import TripleIdentities

/-!
The only branch in the fourth-tail check for B₂ for which the original
normalizer needed its six-class guard. This proof works with elementary
abelian orbits and the diagonal identity.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

theorem commute_of_fixed {x y : A} (h : G.conj x y = x) : G.Commutes x y := by
  apply G.comm_eq_one_iff.mp
  change G.inv x * G.conj x y = G.one
  rw [h, G.invMul]

theorem ignore_tail {x y a : A} (hxy : G.Commutes x y) (hya : G.Commutes y a) :
    G.comm (x*y) a = G.comm x a := by
  rw [show x*y = y*x from hxy, G.comm_mul_left, G.comm_eq_one_iff.mpr hya, G.conj_one, G.oneMul]

theorem ignore_shift {E : A → Prop} (he : G.Elementary E) {d : A}
    (hb : G.Elementary (G.Orbit E d)) {e b a : A} (hs : E e) (h : G.Orbit E d b)
    (heq : G.Commutes (G.comm b e) a) : G.comm (G.conj b e) a = G.comm b a := by
  rw [G.comm_conj_right b e]
  exact G.ignore_tail (hb.comm h (G.orbit_shift he hb hs h)) heq

theorem fixed_tail {E : A → Prop} (he : G.Elementary E) {d : A}
    (hb : G.Elementary (G.Orbit E d)) {e k a b : A} (hs : E e) (hk : E k)
    (h : G.Orbit E d b) (heq : G.conj a e = a*k) (hak : G.Commutes a k)
    (hr : G.comm (G.conj (G.conj b e) k) a = G.comm b a)
    (hd : G.Commutes (G.comm b a) (G.comm d e)) :
    G.Commutes (G.comm (G.comm b a) d) e := by
  have h₁ := G.orbit_shift he hb hk (G.orbit_stable he h hs)
  have h₂ := G.orbit_stable he (G.orbit_self he d) hs
  apply G.commute_of_fixed
  rw [G.conjugate_comm, G.conjugate_comm, heq, G.comm_mul_right, G.conjugate_comm,
    G.conjugate_fixed hak, hr, G.comm_mul_left, G.comm_eq_one_iff.mpr (hb.comm h₁ h₂),
    G.conj_one, G.oneMul, G.comm_conj_right d e, G.comm_mul_right,
    G.comm_eq_one_iff.mpr hd, G.oneMul]
  have h₃ := hb.comm (G.orbit_shift he hb hs (G.orbit_self he d)) (G.orbit_self he d)
  exact G.conjugate_fixed (G.commutes_bracket hd.symm h₃).symm

end UniversalInvolutionGroup.GroupLaws

namespace UniversalInvolutionGroup.Model

variable (M : Model k A)

theorem rotate {x y z : A} (hx : square M.mul x = M.one)
    (hy : square M.mul y = M.one) (hz : square M.mul z = M.one)
    (h : M.groupLaws.Commutes x z) :
    M.groupLaws.comm (M.groupLaws.comm x y) z = M.groupLaws.comm (M.groupLaws.comm z y) x := by
  obtain ⟨E, he, ex, ez⟩ := M.groupLaws.two_elem hx hz h
  rw [M.sq_symm hx hy, M.sq_symm hz hy]
  exact M.groupLaws.rotate_two he (M.elementary_orbit he hy) (M.groupLaws.orbit_self he _) ex ez

theorem triple_tail {y a c d : A} (hy : square M.mul y = M.one)
    (ha : square M.mul a = M.one) (hc : square M.mul c = M.one)
    (hd : square M.mul d = M.one) (hyc : M.groupLaws.Commutes y c)
    (hpc : M.groupLaws.Commutes (M.groupLaws.comm y a) c)
    (hqy : M.groupLaws.Commutes (M.groupLaws.comm a c) y) :
    let k := M.groupLaws.comm
    let t := k (k (k (k (k y a) d) c) a) d
    M.groupLaws.Commutes t a ∧ M.groupLaws.Commutes t c ∧ M.groupLaws.Commutes t y := by
  let G := M.groupLaws
  let p := G.comm y a
  let q := G.comm c a
  let v := G.comm d c
  let u := G.comm d y
  let r := G.comm (G.comm d p) c
  let R := G.comm r a
  let H := G.comm R d
  obtain ⟨E, he, ey, ec, ep, eq⟩ := M.triple_elem hy ha hc hyc hpc hqy
  let B := G.Orbit E d
  have hb : G.Elementary B := M.elementary_orbit he hd
  have hx := M.elementary_orbit hb ha
  have bd := G.orbit_self he d
  have bv : B v := G.orbit_shift he hb ec bd
  have bu : B u := G.orbit_shift he hb ey bd
  have bp := G.orbit_shift he hb ep bd
  have br : B r := G.orbit_shift he hb ec bp
  have hr : r = G.comm v p := G.rotate_two he hb bd ep ec
  have xR : G.Orbit B a R := G.orbit_comm hb hx br
  have xH : G.Orbit B a H := hx.mul (hx.inv xR) (G.orbit_stable hb xR bd)
  have rpu : G.Commutes r p := by
    rw [hr]
    exact (M.sq_comm_right (hb.sq bv) (he.sq ep)).symm
  have rcu : G.Commutes r c := (M.sq_comm_right (hb.sq bp) hc).symm
  have Hv : G.Commutes R v := by
    unfold R
    rw [hr, M.sq_symm (M.comm_square_mem (hb.sq bv) (he.sq ep)) ha]
    rw [M.sq_symm (hb.sq bv) (he.sq ep)]
    exact M.commute_pair_triple ha (he.sq ep) (hb.sq bv) (M.sq_comm_right hy ha)
  have Hu : G.Commutes R u := by
    have e := G.polarize he hb ha ey ec ep eq rfl rfl M.diagonal
    have shift : G.comm (G.comm (G.conj u c) q) a = G.comm (G.comm u q) a := by
      have h : G.Commutes (G.comm (G.comm u c) q) a := M.diagonal u c a (hb.sq bu) hc ha
      rw [G.comm_conj_right u c, G.split_shift he hb bu (G.orbit_shift he hb ec bu) eq]
      exact G.ignore_tail (hb.comm (G.orbit_shift he hb eq bu)
        (G.orbit_shift he hb eq (G.orbit_shift he hb ec bu))) h
    have e' : R = G.comm (G.comm u q) a := e.symm.trans shift
    rw [e', M.sq_symm (M.comm_square_mem (hb.sq bu) (he.sq eq)) ha,
      M.sq_symm (hb.sq bu) (he.sq eq)]
    exact M.commute_pair_triple ha (he.sq eq) (hb.sq bu) (M.sq_comm_right hc ha)
  dsimp only
  rw [M.sq_symm (M.comm_square_mem hy ha) hd]
  refine ⟨hx.comm xH (G.orbit_self hb a), ?_, ?_⟩
  · have shift : G.conj a c = G.mul a q := by
      rw [G.comm_conj_right, M.sq_symm ha hc]
    apply G.fixed_tail he hb ec eq br shift (M.sq_comm_right hc ha) _ Hv
    rw [G.conjugate_fixed rcu]
    exact G.ignore_shift he hb eq br (M.diagonal (G.comm d p) c a (hb.sq bp) hc ha)
  · have shift : G.conj a y = G.mul a p := by
      rw [G.comm_conj_right, M.sq_symm ha hy]
    apply G.fixed_tail he hb ey ep br shift (M.sq_comm_right hy ha) _ Hu
    rw [G.conj_comp, show G.mul y p = G.mul p y from he.comm ey ep, ← G.conj_comp,
      G.conjugate_fixed rpu]
    apply G.ignore_shift he hb ey br
    rw [hr, G.rotate_two he hb bv ep ey]
    exact M.diagonal v y a (hb.sq bv) hy ha

end UniversalInvolutionGroup.Model
