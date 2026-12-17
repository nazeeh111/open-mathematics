import Lean

/-!
Abstract soundness of the decision trees for matchings of outside
links.  A station is a set of triangles together with a family
of offers.  For a four-spoke star take one offer consisting of all
its triangles.  For a larger star the offers are the consecutive pairs.
-/

namespace LadderStrategy

variable {V : Type}

structure Station (V : Type) where
  member : V → Prop
  offer : Nat → V → Prop
  inside : ∀ k x, offer k x → member x

def covers (s : Station V) (a : V → Prop) :=
  ∀ k, ∃ x, s.offer k x ∧ a x

structure Table (V : Type) where
  possible : V → V → Prop
  single : V → Prop
  double : V → V → Prop
  pool : Station V → Prop

/-- An outside matching and one simultaneous choice of offer at each station. -/
structure Play (t : Table V) where
  edge : V → V → Prop
  allowed : ∀ x y, edge x y → t.possible x y
  reverse : ∀ x y, edge x y → edge y x
  exclusive : ∀ x y z, edge x y → edge x z → y = z
  pick : Station V → Nat

variable {t : Table V}

def occupied (p : Play t) (x : V) := ∃ y, p.edge x y
def free (p : Play t) (s : Station V) :=
  ∀ x, s.member x → ¬ occupied p x

def pending (t : Table V) (forced : V → Prop) (x : V) :=
  t.single x ∨ ∃ y, forced y ∧ t.double x y

def disjoint (s u : Station V) :=
  ∀ x, s.member x → ¬ u.member x

/-- The four ways in which a play can be covered. -/
inductive Win (p : Play t) : Prop where
  | one {x} : occupied p x → t.single x → Win p
  | two {x y} : occupied p x → occupied p y → ¬ p.edge x y → t.double x y → Win p
  | localOne {x s} : t.pool s → free p s → s.offer (p.pick s) x →
      pending t (occupied p) x → Win p
  | localTwo {x y s u} : t.pool s → t.pool u → free p s → free p u →
      disjoint s u → s.offer (p.pick s) x → u.offer (p.pick u) y →
      t.double x y → Win p

/-- A certificate at a node of the decision tree. -/
inductive Support (t : Table V) (f : V → Prop) : (V → Prop) → Prop where
  | one {s} : t.pool s → covers s (pending t f) → Support t f s.member
  | two {s u} {a b : V → Prop} :
      t.pool s → t.pool u → disjoint s u →
      covers s a → covers u b →
      (∀ x y, a x → b y → t.double x y) →
      Support t f (fun z => s.member z ∨ u.member z)

def Extends (p : Play t) (f : V → Prop) :=
  (∀ x, f x → occupied p x) ∧ (∀ x y, p.edge x y → f x → f y)

def addPair (f : V → Prop) (x y : V) (z : V) := f z ∨ z=x ∨ z=y

theorem extend {p : Play t} {f : V → Prop} {x y : V}
    (e : Extends p f) (h : p.edge x y) : Extends p (addPair f x y) := by
  constructor
  · intro z hz
    rcases hz with hz | rfl | rfl
    · exact e.1 z hz
    · exact ⟨_,h⟩
    · exact ⟨_,p.reverse _ _ h⟩
  · intro z w zw hz
    rcases hz with hz | rfl | rfl
    · exact Or.inl (e.2 _ _ zw hz)
    · exact Or.inr (Or.inr (p.exclusive _ _ _ zw h))
    · exact Or.inr (Or.inl (p.exclusive _ _ _ zw (p.reverse _ _ h)))

theorem early {p : Play t} {f : V → Prop} {x : V}
    (e : Extends p f) (h : occupied p x) (fresh : ¬f x)
    (a : pending t f x) : Win p := by
  rcases a with a | ⟨y,hy,q⟩
  · exact Win.one h a
  · exact Win.two h (e.1 y hy)
      (fun xy => fresh (e.2 _ _ (p.reverse _ _ xy) hy)) q

theorem survives {p : Play t} {f w : V → Prop}
    (e : Extends p f) (support : Support t f w)
    (survives : ∀ x, w x → ¬ occupied p x) : Win p := by
  cases support with
  | @one s hs good =>
    obtain ⟨x,hx,ok⟩ := good (p.pick s)
    refine Win.localOne hs survives hx ?_
    rcases ok with ok | ⟨y,hy,r⟩
    · exact Or.inl ok
    · exact Or.inr ⟨y,e.1 _ hy,r⟩
  | @two s u a b hs hu sep good other rect =>
    obtain ⟨x,hx,q⟩ := good (p.pick s)
    obtain ⟨y,hy,r⟩ := other (p.pick u)
    exact Win.localTwo hs hu (fun z hz => survives z (Or.inl hz))
      (fun z hz => survives z (Or.inr hz)) sep hx hy (rect x y q r)

/-- Branch only on pairs that hit the support, use two fresh ends,
and avoid the candidates that would give an immediate win. -/
inductive Certificate (t : Table V) : (V → Prop) → Prop where
  | node {f w : V → Prop} :
      Support t f w → (∀ x, w x → ¬ f x) →
      (∀ x y, w x → t.possible x y → ¬ f x → ¬ f y →
        ¬ pending t f x → ¬ pending t f y → Certificate t (addPair f x y)) →
      Certificate t f

theorem sound {f : V → Prop} (proof : Certificate t f)
    (p : Play t) (e : Extends p f) : Win p := by
  induction proof with
  | @node f w support disjointFromKnown _ ih =>
    by_cases h : ∃ x y, w x ∧ p.edge x y
    · obtain ⟨x,y,hx,xy⟩ := h
      have nx := disjointFromKnown x hx
      have ny : ¬ f y := fun hy => nx (e.2 y x (p.reverse _ _ xy) hy)
      by_cases a : pending t f x
      · exact early e ⟨y,xy⟩ nx a
      by_cases b : pending t f y
      · exact early e ⟨x,p.reverse _ _ xy⟩ ny b
      exact ih x y hx (p.allowed _ _ xy) nx ny a b (extend e xy)
    · apply survives e support
      rintro x hx ⟨y,q⟩
      exact h ⟨x,y,hx,q⟩

theorem allMatchings (proof : Certificate t (fun _ => False)) (p : Play t) :
    Win p := by
  exact sound proof p ⟨fun _ h => False.elim h,fun _ _ _ h => False.elim h⟩

#print axioms extend
#print axioms early
#print axioms survives
#print axioms sound
#print axioms allMatchings

end LadderStrategy
