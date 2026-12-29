import CentralGeneration
import FiniteCollection

/-!
Elementary abelian orbits and displacements. For elementary abelian E
and a square-one element d, its E-orbit generates another elementary
abelian subgroup B. The conjugates of a square-one a under B do the
same. The coordinate of g modulo this second orbit controls [g,a].
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

structure Elementary (E : A → Prop) : Prop extends G.Closed E where
  sq : ∀ {x}, E x → square G.mul x = G.one
  comm : ∀ {x y}, E x → E y → G.Commutes x y

inductive Span (S : A → Prop) : A → Prop where
  | one : Span S G.one
  | atom {x} : S x → Span S x
  | mul {x y} : Span S x → Span S y → Span S (x*y)

theorem span_commutes {S : A → Prop} {x : A} (h : ∀ y, S y → G.Commutes x y)
    {y : A} (hy : G.Span S y) : G.Commutes x y := by
  induction hy with
  | one => exact (G.mulOne _).trans (G.oneMul _).symm
  | atom hs => exact h _ hs
  | mul _ _ ha hb => exact G.commutes_mul ha hb

theorem elementary_span {S : A → Prop} (sq : ∀ x, S x → square G.mul x = G.one)
    (comm : ∀ x y, S x → S y → G.Commutes x y) : G.Elementary (G.Span S) := by
  have h (x y : A) (hx : G.Span S x) (hy : G.Span S y) : G.Commutes x y :=
    G.span_commutes (fun _ h₁ =>
      (G.span_commutes (fun _ h₂ => comm _ _ h₁ h₂) hx).symm) hy
  have s (x : A) (hx : G.Span S x) : square G.mul x = G.one := by
    induction hx with
    | one => exact G.oneMul _
    | atom hs => exact sq _ hs
    | mul hx hy hs ht =>
      rw [G.square_mul_of_commutes (h _ _ hx hy), hs, ht, G.oneMul]
  refine ⟨⟨.one, fun ha hb => .mul ha hb, ?_⟩, fun hx => s _ hx, fun hx hy => h _ _ hx hy⟩
  intro x hx
  rw [G.inverse_unique (x := x) (y := x) (s _ hx)]
  exact hx

def Orbit (E : A → Prop) (d : A) := G.Span (fun x => ∃ e, E e ∧ x = G.conj d e)

theorem orbit_self {E : A → Prop} (he : G.Elementary E) (d : A) : G.Orbit E d d :=
  .atom ⟨G.one, he.one, (G.conjugate_fixed ((G.mulOne _).trans (G.oneMul _).symm)).symm⟩

theorem orbit_stable {E : A → Prop} (he : G.Elementary E) {d x e : A}
    (hx : G.Orbit E d x) (hs : E e) : G.Orbit E d (G.conj x e) := by
  induction hx with
  | one =>
    rw [G.conj_one]
    exact .one
  | atom h =>
    obtain ⟨b, hb, rfl⟩ := h
    exact .atom ⟨_, he.mul hb hs, G.conj_comp _ _ _⟩
  | mul _ _ hx hy =>
    rw [G.conj_mul]
    exact .mul hx hy

theorem comm_el {E : A → Prop} (he : G.Elementary E) {x y z : A}
    (_hx : E x) (hy : E y) (hz : G.Commutes (x*y) z) :
    G.comm x z = G.comm y z := by
  have e : x = (x*y)*y := by
    rw [G.assoc, show y*y = G.one from he.sq hy, G.mulOne]
  calc
    G.comm x z = G.comm ((x*y)*y) z := congrArg (fun t => G.comm t z) e
    _ = G.comm y z := by
      rw [G.comm_mul_left, G.comm_eq_one_iff.mpr hz, G.conj_one, G.oneMul]

theorem elem_comm_formula {E : A → Prop} (he : G.Elementary E) {x : A} (hx : E x) (y : A) :
    G.comm x y = x * G.conj x y := by
  change G.inv x * G.conj x y = _
  rw [G.inverse_unique (x := x) (y := x) (he.sq hx)]

/-- Having an X factor followed by a B factor, where X is normalized by B. -/
def Factors (X : A → Prop) (w b : A) : Prop := ∃ x, X x ∧ w = x * b

theorem factor_left {X : A → Prop} (hx : G.Elementary X) {v w b : A} (hv : X v)
    (hw : G.Factors X w b) : G.Factors X (v*w) b := by
  obtain ⟨x, he, rfl⟩ := hw
  exact ⟨_, hx.mul hv he, (G.assoc _ _ _).symm⟩

theorem factor_reverse {B : A → Prop} (hb : G.Elementary B) {a b x : A} (h : B b)
    (hx : G.Orbit B a x) : G.Factors (G.Orbit B a) (b*x) b := by
  refine ⟨_, G.orbit_stable hb hx (hb.inv h), ?_⟩
  unfold conj
  rw [G.inv_inv, G.assoc b, G.assoc, G.invMul, G.mulOne]

theorem factor_comm {B : A → Prop} (hb : G.Elementary B) {a : A} (hx : G.Elementary (G.Orbit B a))
    {w b d : A} (hw : G.Factors (G.Orbit B a) w b) (h : B b) (hd : B d) :
    G.Orbit B a (G.comm w d) := by
  obtain ⟨x,hx',rfl⟩ := hw
  rw [G.comm_mul_left, G.comm_eq_one_iff.mpr (hb.comm h hd), G.mulOne]
  exact G.orbit_stable hb (hx.mul (hx.inv hx') (G.orbit_stable hb hx' hd)) h

theorem factor_observe {B : A → Prop} (hb : G.Elementary B) {a : A}
    (hx : G.Elementary (G.Orbit B a)) {w b : A} (hw : G.Factors (G.Orbit B a) w b) :
    G.comm w a = G.comm b a := by
  obtain ⟨x,hx',rfl⟩ := hw
  rw [G.comm_mul_left, G.comm_eq_one_iff.mpr (hx.comm hx' (G.orbit_self hb _)),
    G.conj_one, G.oneMul]

theorem orbit_comm {B : A → Prop} (hb : G.Elementary B) {a : A}
    (hx : G.Elementary (G.Orbit B a)) {b : A} (h : B b) : G.Orbit B a (G.comm b a) := by
  rw [G.comm_flip]
  exact hx.inv (hx.mul (hx.inv (G.orbit_self hb _)) (G.orbit_stable hb (G.orbit_self hb _) h))

end UniversalInvolutionGroup.GroupLaws

namespace UniversalInvolutionGroup.Model

variable (M : Model n A)

theorem elementary_orbit {E : A → Prop} (he : M.groupLaws.Elementary E) {d : A}
    (hd : square M.mul d = M.one) : M.groupLaws.Elementary (M.groupLaws.Orbit E d) := by
  apply M.groupLaws.elementary_span
  · rintro _ ⟨e, _, rfl⟩
    exact M.groupLaws.conj_square_one hd e
  · rintro _ _ ⟨e, le, rfl⟩ ⟨f, lf, rfl⟩
    exact M.conjugates_commute_of_commuting_square_one hd (he.sq le) (he.sq lf) (he.comm le lf)

end UniversalInvolutionGroup.Model
