import Std

/-!
Passage calculations for a four-edge cut. The two straight pairings are called
x and y. A true bit denotes odd parity. D records existence of disjoint paths,
without requiring any particular parity. No finiteness assumption on the set
of decompositions or decidability assumption on the offers is used.
-/
namespace Passages

structure Profile where
  cap : Bool → Prop
  x : Bool → Prop
  y : Bool → Prop
  dc : Prop
  dx : Prop
  dy : Prop

def Coherent (p : Profile) : Prop :=
  ∃ a b : Bool, p.x a ∧ p.y b ∧ p.cap (a ^^ b)

def OpenAt (offer : Bool → Prop) (other : Prop) : Prop := offer false ∨ other

structure Safe (p : Profile) : Prop where
  cap : OpenAt p.cap (p.dx ∨ p.dy)
  x : OpenAt p.x (p.dc ∨ p.dy)
  y : OpenAt p.y (p.dc ∨ p.dx)

def Flexible (p : Profile) : Prop :=
  p.dc ∨ p.dx ∨ p.dy ∨ (∀ z, p.cap z) ∨ (∀ z, p.x z) ∨ (∀ z, p.y z)

structure Good (p : Profile) : Prop where
  coherent : Coherent p
  safe : Safe p

def CanClose (p : Profile) : Prop := p.cap false ∨ p.x false ∨ p.y false

def one : Profile where
  cap b := b = false
  x b := b = false
  y b := b = false
  dc := False
  dx := False
  dy := False

theorem singleton : Good one :=
  ⟨⟨false, false, rfl, rfl, rfl⟩, ⟨.inl rfl, .inl rfl, .inl rfl⟩⟩

private theorem someEven :
    ∀ a b : Bool, (a ^^ b) = false ∨ a = false ∨ b = false := by decide

theorem close {p : Profile} : Coherent p → CanClose p
  | ⟨a,b,hx,hy,hc⟩ =>
    match someEven a b with
    | .inl h => .inl (h ▸ hc)
    | .inr (.inl h) => .inr (.inl (h ▸ hx))
    | .inr (.inr h) => .inr (.inr (h ▸ hy))

/-- Guaranteed operations along two joining edges. These are implications
because additional, unused offers on the composite are harmless. -/
structure Series (l r p : Profile) : Prop where
  middle : ∀ a, l.cap a → r.cap a → p.cap a ∧ p.dc
  aroundRight : ∀ a, l.cap a → (r.dx ∨ r.dy) → p.cap a
  aroundLeft : ∀ a, r.cap a → (l.dx ∨ l.dy) → p.cap a
  xx : ∀ a c, l.x a → r.x c → p.x (!(a ^^ c))
  yy : ∀ b d, l.y b → r.y d → p.x (!(b ^^ d))
  xy : ∀ a d, l.x a → r.y d → p.y (!(a ^^ d))
  yx : ∀ b c, l.y b → r.x c → p.y (!(b ^^ c))
  through : (l.dx ∨ l.dy) → (r.dx ∨ r.dy) → p.dx ∨ p.dy

private theorem bits :
    ∀ a b c d : Bool,
    ((!(a ^^ c)) ^^ (!(a ^^ d))) = (c ^^ d) ∧
    ((a ^^ b) ≠ (c ^^ d) →
      (∀ z : Bool, (!(a ^^ c)) = z ∨ (!(b ^^ d)) = z) ∧
      (∀ z : Bool, (!(a ^^ d)) = z ∨ (!(b ^^ c)) = z)) := by decide

variable {l r p : Profile}

private theorem capSafe (j : Series l r p) (a : Safe l) (b : Safe r) :
    OpenAt p.cap (p.dx ∨ p.dy) :=
  match a.cap, b.cap with
  | .inl x, .inl y => .inl (j.middle false x y).1
  | .inl x, .inr y => .inl (j.aroundRight false x y)
  | .inr x, .inl y => .inl (j.aroundLeft false y x)
  | .inr x, .inr y => .inr (j.through x y)

private theorem available {f : Bool → Prop} {a b : Bool}
    (u : f a) (v : f b) (cover : ∀ z, a = z ∨ b = z) : ∀ z, f z :=
  fun z => (cover z).elim (fun h => h ▸ u) (fun h => h ▸ v)

/-- In a series composition we use no assumption of flexibility on a child.
In particular either child can be a single vertex. -/
theorem series (j : Series l r p) (L : Good l) (R : Good r) :
    Good p ∧ Flexible p :=
  match L.coherent, R.coherent with
  | ⟨a,b,ha,hb,hab⟩, ⟨c,d,hc,hd,hcd⟩ =>
    let xx := j.xx a c ha hc
    let xy := j.xy a d ha hd
    let safe := capSafe j L.safe R.safe
    if h : (a ^^ b) = (c ^^ d) then
      let mid := j.middle (c ^^ d) (h ▸ hab) hcd
      ⟨⟨⟨_,_,xx,xy,(bits a b c d).1.symm ▸ mid.1⟩,
        ⟨safe, .inr (.inl mid.2), .inr (.inl mid.2)⟩⟩, .inl mid.2⟩
    else
      let alt := (bits a b c d).2 h
      let allX := available xx (j.yy b d hb hd) alt.1
      let allY := available xy (j.yx b c hb hc) alt.2
      let newSafe : Safe p := ⟨safe, .inl (allX false), .inl (allY false)⟩
      let cap : p.cap false :=
        match L.safe.cap, R.safe.cap with
        | .inl u, .inl v => (j.middle false u v).1
        | .inl u, .inr v => j.aroundRight false u v
        | .inr u, .inl v => j.aroundLeft false v u
        | .inr u, .inr v =>
          match a ^^ b, hab, c ^^ d, hcd, h with
          | false, e, _, _, _ => j.aroundRight false e v
          | true, _, false, e, _ => j.aroundLeft false e u
          | true, _, true, _, f => False.elim (f rfl)
      ⟨⟨⟨false,false,allX false,allY false,cap⟩,newSafe⟩,
        .inr (.inr (.inr (.inr (.inl allX))))⟩

/-- The three passage tests imposed on a rooted simple piece after expansion.
For a shortcut test, the existential option is a pairing different from the
prescribed one, witnessed by disjoint paths. -/
structure LocalTests (a : Profile) : Prop where
  available : (∃ z, a.cap z) ∧ (∃ z, a.x z) ∧ (∃ z, a.y z)
  twists : ∀ s t, a.cap (s ^^ t) ∨ a.x s ∨ a.y t
  untoggled : (a.cap false ∨ a.dx ∨ a.dy) ∧
              (a.x false ∨ a.dc ∨ a.dy) ∧ (a.y false ∨ a.dc ∨ a.dx)
  toggled : (a.cap true ∨ a.dx ∨ a.dy) ∨
            (a.x true ∨ a.dc ∨ a.dy) ∨ (a.y true ∨ a.dc ∨ a.dx)

private theorem complement :
    ∀ a b c : Bool, (a ^^ b) ≠ c →
      ((!a ^^ !b) = (a ^^ b)) ∧ ((!a ^^ b) = c) ∧ ((a ^^ !b) = c) := by decide

theorem liftCoherent (h : LocalTests p) : Coherent p :=
  match h.available with
  | ⟨⟨c,hc⟩, ⟨a,ha⟩, ⟨b,hb⟩⟩ =>
    if yes : (a ^^ b) = c then
      ⟨a,b,ha,hb,yes.symm ▸ hc⟩
    else
      let eq := complement a b c yes
      match h.twists (!a) (!b) with
      | .inl hm => ⟨a,b,ha,hb,eq.1 ▸ hm⟩
      | .inr (.inl hx) => ⟨!a,b,hx,hb,eq.2.1.symm ▸ hc⟩
      | .inr (.inr hy) => ⟨a,!b,ha,hy,eq.2.2.symm ▸ hc⟩

private theorem allBits {f : Bool → Prop} (a : f false) (b : f true) : ∀ z, f z
  | false => a
  | true => b

theorem lift (h : LocalTests p) : Good p ∧ Flexible p :=
  let g : Good p := ⟨liftCoherent h, h.untoggled.1, h.untoggled.2.1, h.untoggled.2.2⟩
  let fd : p.dc → Flexible p := fun d => .inl d
  let fx : p.dx → Flexible p := fun d => .inr (.inl d)
  let fy : p.dy → Flexible p := fun d => .inr (.inr (.inl d))
  ⟨g, match h.toggled with
  | .inl hc => hc.elim
      (fun t => h.untoggled.1.elim
       (fun z => .inr (.inr (.inr (.inl (allBits z t))))) (fun d => d.elim fx fy))
      (fun d => d.elim fx fy)
  | .inr (.inl hx) => hx.elim
      (fun t => h.untoggled.2.1.elim
       (fun z => .inr (.inr (.inr (.inr (.inl (allBits z t)))))) (fun d => d.elim fd fy))
      (fun d => d.elim fd fy)
  | .inr (.inr hy) => hy.elim
      (fun t => h.untoggled.2.2.elim
       (fun z => .inr (.inr (.inr (.inr (.inr (allBits z t)))))) (fun d => d.elim fd fx))
      (fun d => d.elim fd fx)⟩

/-- Recognized outputs of the transfer calculus. The graph interpretation
(the verification of LocalTests on an expanded simple piece, the origin of
a Series witness, and the relation to actual paths) is external. -/
inductive Derived : Profile → Prop where
  | bare : Derived one
  | simple {q} : LocalTests q → Derived q
  | link {a b q} : Derived a → Derived b → Series a b q → Derived q

theorem guarantees : ∀ {q : Profile}, Derived q → Good q ∧ (q = one ∨ Flexible q)
  | _, .bare => ⟨singleton, .inl rfl⟩
  | _, .simple test => ⟨(lift test).1, .inr (lift test).2⟩
  | _, .link a b j =>
    let u := series j (guarantees a).1 (guarantees b).1
    ⟨u.1, .inr u.2⟩

theorem closure (d : Derived p) : CanClose p := close (guarantees d).1.coherent

private theorem agree :
    ∀ a b c d : Bool, a = c ∨ b = d ∨ (a ^^ b) = (c ^^ d) := by decide

/-- The two sides of a cut have their ports in a common order. -/
theorem splice (x : Derived l) (y : Derived r) :
    (∃ a, l.x a ∧ r.x a) ∨ (∃ b, l.y b ∧ r.y b) ∨ (∃ c, l.cap c ∧ r.cap c) :=
  match (guarantees x).1.coherent, (guarantees y).1.coherent with
  | ⟨a,b,ha,hb,hc⟩, ⟨c,d,hd,he,hf⟩ =>
    match agree a b c d with
    | .inl h => .inl ⟨c,h ▸ ha,hd⟩
    | .inr (.inl h) => .inr (.inl ⟨d,h ▸ hb,he⟩)
    | .inr (.inr h) => .inr (.inr ⟨c ^^ d,h ▸ hc,hf⟩)

end Passages
