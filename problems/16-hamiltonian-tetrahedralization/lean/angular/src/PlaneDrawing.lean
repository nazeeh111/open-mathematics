import PlaneStrip

/-!
# The charge rule on a labelled straight drawing

A layout supplies endpoint and face labels. The drawing supplies actual
planar points, lists of intermediate sites and the local rotation data.
Tags recover the old side from an incident ray and the old face from an
ordered sector. No charge assignment, availability bits, angular inequality
for blocked sides or common selection is required.
-/

noncomputable section
open scoped Classical
namespace PlaneCharge

/-- A rim fan lies in the closed sector between the two rim sides.
That sector has positive width strictly less than a half-turn. -/
def RimFan (x : Point) (N : Finset Point) :=
  ∃ u v : Point, 0 < area x u v ∧ ∀ z ∈ N, Sector x u v z

theorem Sector.bound {x u v z : Point} (s : Sector x u v z)
    (pos : 0 < area x u v) (ne : z ≠ x) :
    score (u.2-v.2,v.1-u.1) z < score (u.2-v.2,v.1-u.1) x := by
  have eq : score (u.2-v.2,v.1-u.1) x - score (u.2-v.2,v.1-u.1) z =
      area x u z + area x z v := by unfold score area; ring
  by_contra! gt
  have uz : area x u z = 0 := by linarith only [s.1,s.2,eq,gt]
  have vz : area x z v = 0 := by linarith only [s.1,s.2,eq,gt]
  have zero (L : Point) : score L z = score L x := by
    have r := relation x u v z L
    rw [flip x z v,flip x u z,vz,uz] at r
    simp only [neg_zero,zero_mul,add_zero] at r
    exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left pos.ne')
  apply ne
  exact Prod.ext (by simpa [score] using zero (1,0)) (by simpa [score] using zero (0,1))

theorem Star.off {x : Point} {N : Finset Point} {s : Spoke}
    (h : Star x N s) (c : Charged x s) : ¬ RimFan x N := by
  rintro ⟨u,v,positive,all⟩
  obtain ⟨xy,xa,xb,_⟩ := h.side.different
  exact h.side.no_peak c _ ((all _ h.tip).bound positive xy.symm)
    ((all _ h.left).bound positive xa.symm) ((all _ h.right).bound positive xb.symm)

/-- The exceptional flag means that a proper expansion itself suffices
for this side. Ordinary layouts leave every flag false. -/
structure Layout where
  eligible : Nat → Bool
  site : Nat → Bool → Nat
  face : Nat → Bool → Nat
  rim : Nat → Bool
  special : Nat → Bool := fun _ => false

/-- The resident sides around an old site can include inserted rays.
Only the first and last base of a strip need old-side tags. -/
structure Scene where
  pos : Nat → Point
  fan : Nat → Finset Point
  chain : Nat → Strip
  sideTag : Nat → Point → Nat
  faceTag : Nat → Point → Point → Nat

def Scene.ray (D : Scene) (i : Nat) (q : Bool) := (D.chain i).spoke q

/-- Local incidence tests at an endpoint, independent of which sides
turn out to be unavailable. The two labels of a face pair need no
prescribed orientation. -/
structure View (A : Layout) (D : Scene) (i x : Nat) (q : Bool) : Prop where
  origin : (D.chain i).endAt q = D.pos x
  tip : (D.ray i q).tip ∈ D.fan x
  left : (D.ray i q).left ∈ D.fan x
  right : (D.ray i q).right ∈ D.fan x
  clearLeft : ∀ z ∈ D.fan x, z ≠ (D.ray i q).tip → z ≠ (D.ray i q).left →
    ¬ Sector (D.pos x) (D.ray i q).tip (D.ray i q).left z
  clearRight : ∀ z ∈ D.fan x, z ≠ (D.ray i q).tip → z ≠ (D.ray i q).right →
    ¬ Sector (D.pos x) (D.ray i q).right (D.ray i q).tip z
  identify : D.sideTag x (D.ray i q).tip = i
  faceL : ∃ b, A.face i b = D.faceTag x (D.ray i q).tip (D.ray i q).left
  faceR : ∃ b, A.face i b = D.faceTag x (D.ray i q).right (D.ray i q).tip

structure Straight (A : Layout) (D : Scene) : Prop where
  columns : ∀ i, A.eligible i = true → (D.chain i).Valid
  views : ∀ i, A.eligible i = true → ∀ q, View A D i (A.site i q) q
  rim : ∀ x, A.rim x = true → RimFan (D.pos x) (D.fan x)
  degree : ∀ i, A.eligible i = true → ∀ q, A.rim (A.site i q) = false →
    5 ≤ (D.fan (A.site i q)).card

/-- A witnessed open crossing, an alignment, or a special proper
expansion. The meaning of the special flag is external to geometry. -/
def Offered (A : Layout) (D : Scene) (i : Nat) :=
  (D.chain i).CanChange ∨ (A.special i = true ∧ (D.chain i).inner ≠ [])

def Denied (A : Layout) (D : Scene) (i : Nat) :=
  A.eligible i = true ∧ ¬ Offered A D i

def SiteOf (A : Layout) (D : Scene) (i : Nat) := A.site i (D.chain i).pay

variable {A : Layout} {D : Scene} {i j k x : Nat} {q r : Bool}

theorem View.star (v : View A D i x q) (h : (D.chain i).Valid) :
    Star (D.pos x) (D.fan x) (D.ray i q) :=
  ⟨v.origin ▸ Strip.end_side h q,v.tip,v.left,v.right,v.clearLeft,v.clearRight⟩

theorem View.different (a : View A D i x q) (b : View A D j x r) (ne : i ≠ j) :
    (D.ray i q).tip ≠ (D.ray j r).tip := by
  intro e
  exact ne (a.identify.symm.trans ((congrArg (D.sideTag x) e).trans b.identify))

theorem View.same_face (a : View A D i x q) (b : View A D j x r)
    (l : (D.ray i q).left = (D.ray j r).tip)
    (t : (D.ray j r).right = (D.ray i q).tip) : ∃ s u, A.face i s = A.face j u := by
  obtain ⟨s,e⟩ := a.faceL
  obtain ⟨u,f⟩ := b.faceR
  exact ⟨s,u,by rw [e,f,t,l]⟩

theorem Straight.view (h : Straight A D) (eligible : A.eligible i = true)
    (atSite : A.site i q = x) : View A D i x q :=
  atSite ▸ h.views i eligible q

theorem Straight.charge (h : Straight A D) (bad : Denied A D i)
    (atSite : SiteOf A D i = x) : Charged (D.pos x) (D.ray i (D.chain i).pay) := by
  have e := (h.view bad.1 atSite).origin
  rw [← e]
  exact Strip.pays (h.columns _ bad.1) (fun good => bad.2 (.inl good))

theorem Straight.interior (h : Straight A D) (bad : Denied A D i) :
    A.rim (SiteOf A D i) = false := by
  have v := h.view bad.1 (rfl : SiteOf A D i = SiteOf A D i)
  by_cases e : A.rim (SiteOf A D i) = true
  · exact ((v.star (h.columns _ bad.1)).off (h.charge bad rfl) (h.rim _ e)).elim
  · exact Bool.eq_false_iff.mpr e

theorem Straight.large (h : Straight A D) (bad : Denied A D i)
    (atSite : SiteOf A D i = x) : 5 ≤ (D.fan x).card :=
  atSite ▸ h.degree i bad.1 (D.chain i).pay (h.interior bad)

theorem Straight.neighbors (h : Straight A D) (u : Denied A D i) (v : Denied A D j)
    (ne : i ≠ j) (same : SiteOf A D i = SiteOf A D j) :
    ∃ s t, A.face i s = A.face j t := by
  have ai := h.view u.1 same
  have aj := h.view v.1 (rfl : SiteOf A D j = SiteOf A D j)
  have pair := (ai.star (h.columns _ u.1)).adjacent (aj.star (h.columns _ v.1))
    (h.large u same) (h.charge u same) (h.charge v rfl) (ai.different aj ne)
  rcases pair with ⟨p,t⟩ | ⟨p,t⟩
  · exact ai.same_face aj p t
  · obtain ⟨a,b,e⟩ := aj.same_face ai t p
    exact ⟨b,a,e.symm⟩

theorem Straight.capacity (h : Straight A D)
    (u : Denied A D i) (v : Denied A D j) (w : Denied A D k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : SiteOf A D i = x) (b : SiteOf A D j = x) (c : SiteOf A D k = x) : False := by
  have ai := h.view u.1 a
  have aj := h.view v.1 b
  have ak := h.view w.1 c
  exact (ai.star (h.columns _ u.1)).capacity (aj.star (h.columns _ v.1))
    (ak.star (h.columns _ w.1)) (h.large u a) (h.charge u a) (h.charge v b)
    (h.charge w c) (ai.different aj ij) (ai.different ak ik) (aj.different ak jk)

#print axioms Star.off
#print axioms Straight.interior
#print axioms Straight.neighbors
#print axioms Straight.capacity

end PlaneCharge
