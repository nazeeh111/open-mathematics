import Std

namespace FlatBridgeConnectivity

/-- A walk using only vertices admitted by ok. -/
inductive Route {V : Type} (edge : V → V → Prop) (ok : V → Prop) : V → V → Prop
  | stay {v} : ok v → Route edge ok v v
  | step {u v w} : ok u → edge u v → Route edge ok v w → Route edge ok u w

namespace Route
theorem one {V} {E : V → V → Prop} {ok : V → Prop} {u v : V}
    (hu : ok u) (hv : ok v) (e : E u v) : Route E ok u v := .step (v:=v) hu e (.stay hv)

theorem append {V} {E : V → V → Prop} {ok} {u v w} (p : Route E ok u v)
    (q : Route E ok v w) : Route E ok u w := by
  induction p with
  | stay => exact q
  | step a e _ ih => exact .step a e (ih q)

theorem start {V} {E : V → V → Prop} {ok} {u v} (p : Route E ok u v) : ok u := by
  cases p <;> assumption

theorem lift {V W} {E : V → V → Prop} {F : W → W → Prop} {ok av} (f : V → W)
    (keep : ∀ x, ok x → av (f x))
    (stepMap : ∀ x y, ok x → ok y → E x y → Route F av (f x) (f y)) :
    ∀ {x y}, Route E ok x y → Route F av (f x) (f y) := by
  intro x y p
  induction p with
  | stay h => exact .stay (keep _ h)
  | step h e rest ih => exact (stepMap _ _ h rest.start e).append ih

theorem reverse {V} {E : V → V → Prop} {ok} (sym : ∀ x y, E x y → E y x) :
    ∀ {u v}, Route E ok u v → Route E ok v u := by
  intro u v p
  induction p with
  | stay h => exact .stay h
  | step h e rest ih => exact ih.append (.step rest.start (sym _ _ e) (.stay h))
end Route

def Connected {V} (E : V → V → Prop) := ∀ u v, Route E (fun _ => True) u v
def AfterDeletion {V} (E : V → V → Prop) :=
  ∀ (d u v : V), u ≠ d → v ≠ d → Route E (· ≠ d) u v
def TwoConnected {V} (E : V → V → Prop) :=
  Connected E ∧ AfterDeletion E ∧ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c

/-- The replaced vertex is none. Its only neighbors are a and b. -/
def original {V} (E : V → V → Prop) (a b : V) : Option V → Option V → Prop
  | none,none => False
  | none,some v | some v,none => v=a ∨ v=b
  | some v,some w => E v w

inductive Split (V : Type)
  | left | right | old (v : V)

def splitEdge {V} (E : V → V → Prop) (a b : V) : Split V → Split V → Prop
  | .left,.right | .right,.left => True
  | .left,.old v | .old v,.left => v=a
  | .right,.old v | .old v,.right => v=b
  | .old v,.old w => E v w
  | _,_ => False

private def rep {V} : Option V → Split V
  | none => .left
  | some v => .old v

private theorem liftOld {V} {E : V → V → Prop} {a b : V} {ok : Option V → Prop}
    {av : Split V → Prop} (keep : ∀ x, ok x → av (rep x))
    (right : av .right) {u v} (p : Route (original E a b) ok u v) :
    Route (splitEdge E a b) av (rep u) (rep v) := by
  apply Route.lift rep keep _ p
  intro x y hx hy e
  have xx := keep _ hx
  have yy := keep _ hy
  cases x with
  | none =>
    cases y with
    | none => exact False.elim e
    | some t =>
      rcases e with e | e
      · exact .one xx yy e
      · exact Route.step (edge:=splitEdge E a b) (ok:=av) (u:=.left) (v:=Split.right) (w:=.old t) xx trivial (Route.one right yy e)
  | some t =>
    cases y with
    | some w => exact .one xx yy e
    | none =>
      rcases e with e | e
      · exact .one xx yy e
      · exact Route.step (edge:=splitEdge E a b) (ok:=av) (u:=.old t) (v:=Split.right) (w:=.left) xx e (Route.one right yy trivial)

private theorem cutOutside {V} {E : V → V → Prop} {a b d x : V}
    (res : AfterDeletion (original E a b)) (hx : x ≠ d) :
    Route (splitEdge E a b) (· ≠ Split.old d) (.old x) .left := by
  have r := res (some d) (some x) none (by simpa using hx) (by simp)
  exact liftOld (ok := (· ≠ some d))
    (by intro y h; cases y <;> simp_all [rep]) (by simp) r

/-- Any path between exterior vertices after deletion of the old marked
vertex stays entirely among exterior vertices. -/
private theorem outsideConnected {V} {E : V → V → Prop} {a b : V}
    (res : AfterDeletion (original E a b)) (x y : V) : Route E (fun _ => True) x y := by
  let f : Option V → V := fun z => z.getD x
  have r := res none (some x) (some y) (by simp) (by simp)
  apply Route.lift (F := E) f (fun _ _ => trivial) _ r
  intro z t hz ht e
  cases z <;> cases t <;> try contradiction
  exact .step trivial e (.stay trivial)

private theorem insideOld {V} {E : V → V → Prop} {a b : V} {d : Split V}
    (avoid : ∀ x : V, Split.old x ≠ d) {x y : V} (p : Route E (fun _ => True) x y) :
    Route (splitEdge E a b) (· ≠ d) (.old x) (.old y) :=
  Route.lift Split.old (fun v _ => avoid v)
    (fun v w _ _ e => .step (avoid v) e (.stay (avoid w))) p

private theorem symmetricSplit {V} {E : V → V → Prop} {a b : V}
    (sym : ∀ x y, E x y → E y x) (x y) : splitEdge E a b x y → splitEdge E a b y x := by
  cases x <;> cases y <;> simp [splitEdge] <;> exact sym _ _

/-- Splitting a marked degree-two vertex into two adjacent vertices, one at
each old contact, preserves two-connectivity. The proof includes the
cardinality requirement and works for arbitrary finite or infinite carriers. -/
theorem split_twoConnected {V} {E : V → V → Prop} {a b : V} (_distinct : a ≠ b)
    (sym : ∀ x y, E x y → E y x) (conn : Connected (original E a b))
    (res : AfterDeletion (original E a b)) : TwoConnected (splitEdge E a b) := by
  have s := symmetricSplit (a:=a) (b:=b) sym
  constructor
  · have toLeft (u : Split V) : Route (splitEdge E a b) (fun _ => True) u .left := by
      cases u with
      | left => exact .stay trivial
      | right => exact .one trivial trivial trivial
      | old x => exact liftOld (ok := fun _ => True) (fun _ _ => trivial) trivial (conn (some x) none)
    exact fun u v => (toLeft u).append ((toLeft v).reverse s)
  constructor
  · intro d u v hu hv
    cases d with
    | left =>
      have toRight (t : Split V) (h : t ≠ .left) :
          Route (splitEdge E a b) (· ≠ .left) t .right := by
        cases t with
        | left => contradiction
        | right => exact .stay h
        | old x =>
          have path := insideOld (a:=a) (b:=b) (d:=.left) (fun _ => by simp) (outsideConnected res x b)
          exact path.append (.one (by simp) (by simp) rfl)
      exact (toRight u hu).append ((toRight v hv).reverse s)
    | right =>
      have toLeft (t : Split V) (h : t ≠ .right) :
          Route (splitEdge E a b) (· ≠ .right) t .left := by
        cases t with
        | left => exact .stay h
        | right => contradiction
        | old x =>
          have path := insideOld (a:=a) (b:=b) (d:=.right) (fun _ => by simp) (outsideConnected res x a)
          exact path.append (.one (by simp) (by simp) rfl)
      exact (toLeft u hu).append ((toLeft v hv).reverse s)
    | old d =>
      have toLeft (t : Split V) (h : t ≠ .old d) :
          Route (splitEdge E a b) (· ≠ .old d) t .left := by
        cases t with
        | left => exact .stay h
        | right => exact .one h (by simp) trivial
        | old x => exact cutOutside res (by simpa using h)
      exact (toLeft u hu).append ((toLeft v hv).reverse s)
  · exact ⟨.left,.right,.old a,by simp,by simp,by simp⟩

private theorem imageRoute {A V} {E : A → A → Prop} {G : V → V → Prop}
    (f : A → V) (pres : ∀ x y, E x y → G (f x) (f y)) {x y : A}
    (p : Route E (fun _ => True) x y) : Route G (fun _ => True) (f x) (f y) :=
  p.lift f (fun _ _ => trivial) (fun _ _ _ _ e => .one trivial trivial (pres _ _ e))

private theorem imageAvoid {A V} {E : A → A → Prop} {G : V → V → Prop}
    (f : A → V) (inj : ∀ x y, f x = f y → x=y) (pres : ∀ x y, E x y → G (f x) (f y))
    (conn : Connected E) (del : AfterDeletion E) {d : V} {x y : A}
    (hx : f x ≠ d) (hy : f y ≠ d) : Route G (· ≠ d) (f x) (f y) := by
  by_cases hit : ∃ q, f q = d
  · obtain ⟨q,rfl⟩ := hit
    have keep {a : A} (ne : a ≠ q) : f a ≠ f q := fun eq => ne (inj _ _ eq)
    have p := del q x y (fun h => hx (congrArg f h)) (fun h => hy (congrArg f h))
    exact p.lift f (fun _ ne => keep ne) (fun _ _ a b e => .one (keep a) (keep b) (pres _ _ e))
  · have keep (a : A) : f a ≠ d := fun h => hit ⟨a,h⟩
    exact (conn x y).lift f (fun a _ => keep a)
      (fun a b _ _ e => .one (keep a) (keep b) (pres _ _ e))

/-- Gluing two sides along an edge preserves two-connectivity. Only the
existence of its two distinct shared endpoints is needed for connectivity;
the proof allows arbitrary other ambient edges. The right side is allowed
to be just the two endpoints and their edge, as for a singleton old side. -/
theorem glue_twoConnected {A B V} {L : A → A → Prop} {R : B → B → Prop} {G : V → V → Prop}
    (f : A → V) (g : B → V)
    (fi : ∀ x y, f x=f y → x=y) (gi : ∀ x y, g x=g y → x=y)
    (fe : ∀ x y, L x y → G (f x) (f y)) (ge : ∀ x y, R x y → G (g x) (g y))
    (symmetric : ∀ x y, G x y → G y x)
    (covered : ∀ z, (∃ x, f x=z) ∨ (∃ y, g y=z))
    (a₀ a₁ : A) (b₀ b₁ : B) (different : a₀ ≠ a₁)
    (match₀ : f a₀ = g b₀) (match₁ : f a₁ = g b₁)
    (left : TwoConnected L) (rc : Connected R) (rd : AfterDeletion R) : TwoConnected G := by
  have toFirst (z : V) : Route G (fun _ => True) z (f a₀) := by
    rcases covered z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact imageRoute f fe (left.1 x a₀)
    · rw [match₀]
      exact imageRoute g ge (rc y b₀)
  constructor
  · exact fun u v => (toFirst u).append ((toFirst v).reverse symmetric)
  constructor
  · intro d u v hu hv
    have hub : ∃ a b, f a=g b ∧ f a≠d := by
      by_cases h : f a₀=d
      · exact ⟨a₁,b₁,match₁,fun bad => different (fi _ _ (h.trans bad.symm))⟩
      · exact ⟨a₀,b₀,match₀,h⟩
    obtain ⟨a,b,same,safe⟩ := hub
    have toHub (z : V) (hz : z≠d) : Route G (· ≠ d) z (f a) := by
      rcases covered z with ⟨x,rfl⟩ | ⟨y,rfl⟩
      · exact imageAvoid f fi fe left.1 left.2.1 hz safe
      · rw [same]
        exact imageAvoid g gi ge rc rd hz (same ▸ safe)
    exact (toHub u hu).append ((toHub v hv).reverse symmetric)
  · obtain ⟨x,y,z,xy,yz,xz⟩ := left.2.2
    exact ⟨f x,f y,f z,fun h => xy (fi _ _ h),fun h => yz (fi _ _ h),fun h => xz (fi _ _ h)⟩

#print axioms glue_twoConnected
#print axioms split_twoConnected
end FlatBridgeConnectivity
