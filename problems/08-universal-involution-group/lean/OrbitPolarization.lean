import OrbitSwitch

/-!
The rank-three relation [[d,e],[e,a],a] = 1 polarizes inside an
elementary abelian orbit. Only three instances are needed, at e = y,
c and yc.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

theorem rotate_two {E : A → Prop} (he : G.Elementary E) {d : A}
    (hb : G.Elementary (G.Orbit E d)) {b p q : A} (h : G.Orbit E d b) (hp : E p) (hq : E q) :
    G.comm (G.comm b p) q = G.comm (G.comm b q) p := by
  have s := G.orbit_stable he h hp
  have t := G.orbit_stable he h hq
  rw [G.elem_comm_formula hb (G.orbit_shift he hb hp h),
    G.elem_comm_formula hb (G.orbit_shift he hb hq h), G.elem_comm_formula hb h p,
    G.elem_comm_formula hb h q, G.conj_mul, G.conj_mul, G.conj_comp, G.conj_comp,
    show p*q = q*p from he.comm hp hq]
  have e : G.conj b p * G.conj b q = G.conj b q * G.conj b p := hb.comm s t
  rw [G.assoc, G.assoc b (G.conj b q), ← G.assoc (G.conj b p), e,
    G.assoc (G.conj b q)]

theorem translate_shift {x e f : A} (h : G.Commutes e f) :
    G.comm (G.conj x f) e = G.conj (G.comm x e) f := by
  rw [G.conjugate_comm, G.conjugate_fixed h]

theorem split_shift {E : A → Prop} (he : G.Elementary E) {d : A}
    (hb : G.Elementary (G.Orbit E d)) {u v e : A} (hu : G.Orbit E d u) (hv : G.Orbit E d v)
    (hs : E e) : G.comm (u*v) e = G.comm u e * G.comm v e := by
  rw [G.comm_mul_left, G.conjugate_fixed (hb.comm (G.orbit_shift he hb hs hu) hv)]

theorem split_product {E : A → Prop} (he : G.Elementary E) {d : A}
    (hb : G.Elementary (G.Orbit E d)) {u p q : A}
    (hu : G.Orbit E d u) (hp : E p) (hq : E q) :
    G.conj (G.comm u (p*q)) p = G.comm u p * G.comm u q := by
  have eu := G.orbit_stable he hu hp
  rw [G.elem_comm_formula hb hu, G.conj_mul, G.conj_comp,
    G.assoc, show q*p = p*q from he.comm hq hp, ← G.assoc,
    show p*p = G.one from he.sq hp, G.oneMul, G.elem_comm_formula hb hu,
    G.elem_comm_formula hb hu, ← G.assoc, G.assoc u,
    show G.conj u p * u = u * G.conj u p from hb.comm eu hu,
    ← G.assoc, show u*u = G.one from hb.sq hu, G.oneMul]

theorem peel_middle {w l r z a : A} (hc : G.Commutes ((w*l)*(r*z)) a)
    (hl : G.Commutes l a) (hr : G.Commutes r a) (hz : G.Commutes (l*r) z) :
    G.Commutes (w*z) a := by
  have e : (w*l)*(r*z) = (w*z)*(l*r) := by
    rw [G.assoc w, ← G.assoc l, show (l*r)*z = z*(l*r) from hz, G.assoc]
  rw [e] at hc
  have h := G.commutes_mul hc.symm (G.commutes_inv (G.commutes_mul hl.symm hr.symm))
  rw [G.assoc (w*z), G.mulInv, G.mulOne] at h
  exact h.symm

/-- The diagonal relation used for polarization. -/
def Diagonal : Prop :=
  ∀ x e a, square G.mul x = G.one → square G.mul e = G.one → square G.mul a = G.one →
    G.Commutes (G.comm (G.comm x e) (G.comm e a)) a

theorem polarize {E : A → Prop} (he : G.Elementary E) {d : A}
    (hb : G.Elementary (G.Orbit E d)) {a y c p q : A}
    (ha : square G.mul a = G.one) (hy : E y) (hc : E c) (hp : E p) (hq : E q)
    (ey : G.comm y a = p) (ec : G.comm c a = q) (diag : G.Diagonal) :
    G.comm (G.comm (G.conj (G.comm d y) c) q) a = G.comm (G.comm (G.comm d p) c) a := by
  have hd := G.orbit_self he d
  have ep : G.comm (y*c) a = p*q := by
    rw [G.comm_mul_left, ey, ec, G.conjugate_fixed (he.comm hp hc)]
  let u := G.comm d c
  let v := G.conj (G.comm d y) c
  have hv : G.Orbit E d v := G.orbit_stable he (G.orbit_shift he hb hy hd) hc
  have hu : G.Orbit E d u := G.orbit_shift he hb hc hd
  have hl : G.Commutes (G.comm v p) a := by
    have h := diag (G.conj d c) y a (hb.sq (G.orbit_stable he hd hc)) (he.sq hy) ha
    rw [ey, G.translate_shift (he.comm hy hc)] at h
    exact h
  have hr : G.Commutes (G.comm u q) a := by
    have h := diag d c a (hb.sq hd) (he.sq hc) ha
    rw [ec] at h
    exact h
  have hm := diag (G.conj d p) (y*c) a (hb.sq (G.orbit_stable he hd hp))
    (he.sq (he.mul hy hc)) ha
  rw [ep, G.translate_shift (he.comm (he.mul hy hc) hp),
    G.translate_shift (he.comm (he.mul hp hq) hp),
    G.split_product he hb (G.orbit_shift he hb (he.mul hy hc) hd) hp hq,
    G.comm_mul_right d] at hm
  change G.Commutes (G.comm (u*v) p * G.comm (u*v) q) a at hm
  rw [G.split_shift he hb hu hv hp, G.split_shift he hb hu hv hq] at hm
  have hmid := hb.mul (G.orbit_shift he hb hp hv) (G.orbit_shift he hb hq hu)
  have hz := G.orbit_shift he hb hq hv
  have clean := G.peel_middle hm hl hr (hb.comm hmid hz)
  rw [G.rotate_two he hb hd hp hc]
  exact (G.comm_el hb (G.orbit_shift he hb hp hu) hz clean).symm

end UniversalInvolutionGroup.GroupLaws
