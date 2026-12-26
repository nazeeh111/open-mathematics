import SweepMovie

/-! A partial stack. Longitudinal creases are recorded on two pages.
A chamber on a page is specified by the set of arches over the point. -/
namespace Morgan.Stack
open Arches Sweep

abbrev Pages := Bool → Nat → Nat → Prop

def Plane (P : Pages) := ∀ {p a b x y}, P p a b → P p x y → Apart a b x y

def Free (a b x : Nat) := x ≠ a ∧ x ≠ b

def Room (P : Pages) (p : Bool) (x y : Nat) :=
  ∀ {a b}, P p a b → Free a b x ∧ Free a b y ∧ Apart a b x y

variable {P Q R : Pages} {p : Bool} {a b c x y z l r : Nat}

theorem Room.symm (h : Room P p x y) : Room P p y x :=
  fun e => ⟨(h e).2.1,(h e).1,(h e).2.2.symm⟩

theorem Room.trans (h : Room P p x y) (k : Room P p y z) : Room P p x z :=
  fun e => ⟨(h e).1,(k e).2.1,(h e).2.2.trans (k e).2.2⟩

theorem Room.left (h : Room P p x y) : Room P p x x := h.trans h.symm
theorem Room.right (h : Room P p x y) : Room P p y y := Room.trans (Room.symm h) h

def union (P Q : Pages) : Pages := fun p a b => P p a b ∨ Q p a b

theorem Room.add (h : Room P p x y) (k : Room Q p x y) : Room (union P Q) p x y :=
  fun e => e.elim (fun m => h m) (fun m => k m)

theorem Plane.add (h : Plane P) (k : Plane Q)
    (v : ∀ {p a b}, Q p a b → Room P p a b) : Plane (union P Q) := by
  intro p a b x y ab xy
  rcases ab with i|i <;> rcases xy with j|j
  · exact h i j
  · exact (v j i).2.2
  · obtain ⟨f,g,u⟩ := v i j
    exact swap u f.1.symm g.1.symm f.2.symm g.2.symm
  · exact k i j

theorem blank_room {P : Pages} (off : ∀ {a b}, P p a b → False) : Room P p x y :=
  fun e => False.elim (off e)

def Remote (l r x : Nat) := x < l ∨ r < x

def Within (P : Pages) (l r : Nat) :=
  ∀ {p x y}, P p x y → l ≤ x ∧ x ≤ r ∧ l ≤ y ∧ y ≤ r

theorem remote_room (b : Within P l r) (u : Remote l r x) (v : Remote l r y) :
    Room P p x y := by
  intro i j h
  have := b h
  unfold Remote at *
  unfold Free Apart inside
  omega

structure Wall where
  lo : Nat
  hi : Nat
  page : Bool
deriving DecidableEq, Repr

abbrev Ranks := Nat → Wall
abbrev Live := Nat → Prop

def Wall.ok (w : Wall) := w.lo < w.hi
def Wall.clear (w : Wall) (P : Pages) := Room P w.page w.lo w.hi
def Wall.wrap (w v : Wall) := w.lo < v.lo ∧ v.hi < w.hi
def Wall.before (w v : Wall) := w.hi < v.lo

def Distinct (w v : Wall) :=
  w.before v ∨ v.before w ∨ w.wrap v ∨ v.wrap w

theorem Distinct.symm {u v} (h : Distinct u v) : Distinct v u := by
  rcases h with a|b|c|d
  · exact .inr (.inl a)
  · exact .inl b
  · exact .inr (.inr (.inr c))
  · exact .inr (.inr (.inl d))

theorem Wall.wrap_trans {u v w} (h : Wall.wrap u v) (k : v.wrap w) : u.wrap w :=
  ⟨Nat.lt_trans h.1 k.1,Nat.lt_trans k.2 h.2⟩

structure Clean (U : Live) (w : Ranks) (P : Pages) : Prop where
  ok : ∀ {i}, U i → (w i).ok
  distinct : ∀ {i j}, U i → U j → i ≠ j → Distinct (w i) (w j)
  plane : Plane P

def right (d : Int) (page : Bool) := if d = 1 then page else !page

def Hinge (P : Pages) (a b : Wall) (op : Bool) :=
  a.wrap b ∧ a.page = b.page ∧
    P (if op then !a.page else a.page) a.lo b.lo ∧
    P (if op then !a.page else a.page) a.hi b.hi

def Flip (P : Pages) (a b : Wall) (d : Int) :=
  b.page = (!a.page) ∧ (if right d a.page then a.before b else b.before a) ∧
  P a.page a.lo b.hi ∧ P a.page a.hi b.lo

def Placed (w : Ranks) (P : Pages) : Event → Prop
  | .turn op i j => i ≠ j → Hinge P (w i) (w j) op
  | .change d i j => Flip P (w i) (w j) d

def gave : Event → Nat → Prop
  | .turn op i j, k => op = true ∧ (k = i ∨ k = j)
  | .change _ _ j, k => k = j

def born (X : List Event) (i : Nat) := ∃ e ∈ X, gave e i

def touched : Event → Nat → Prop
  | .turn _ i j, k | .change _ i j, k => k = i ∨ k = j

structure Done (X : List Event) (w : Ranks) (P : Pages) : Prop where
  clean : Clean (born X) w P
  placed : ∀ {e}, e ∈ X → Placed w P e
  haveWalls : ∀ {e i}, e ∈ X → touched e i → born X i

def Strict (f : Nat → Nat) := ∀ {a b}, a < b → f a < f b

theorem Strict.lt {f} (m : Strict f) : f a < f b ↔ a < b := by
  constructor
  · intro t
    by_cases h : b < a
    · have := m h; omega
    by_cases e : b = a
    · subst b; omega
    omega
  exact fun h => m h

theorem Strict.ne {f} (m : Strict f) {a b} (e : a ≠ b) : f a ≠ f b := by
  rcases Nat.lt_or_gt_of_ne e with h|h
  · exact Nat.ne_of_lt (m h)
  · exact (Nat.ne_of_lt (m h)).symm

def lift (f : Nat → Nat) (P : Pages) : Pages :=
  fun p a b => ∃ x y, P p x y ∧ a = f x ∧ b = f y

def Wall.map (f : Nat → Nat) (w : Wall) : Wall := ⟨f w.lo,f w.hi,w.page⟩

theorem Room.map {f} (h : Room P p x y) (m : Strict f) : Room (lift f P) p (f x) (f y) := by
  rintro _ _ ⟨a,b,ab,rfl,rfl⟩
  obtain ⟨⟨l,r⟩,⟨u,v⟩,d⟩ := h ab
  refine ⟨⟨m.ne l,m.ne r⟩,⟨m.ne u,m.ne v⟩,?_⟩
  simpa only [Apart,inside,m.lt] using d

theorem Clean.map {U w f} (h : Clean U w P) (m : Strict f) :
    Clean U (fun i => (w i).map f) (lift f P) := by
  constructor
  · exact fun a => m (h.ok a)
  · intro i j hi hj ne
    simpa only [Wall.map,Distinct,Wall.before,Wall.wrap,m.lt] using h.distinct hi hj ne
  · rintro _ _ _ _ _ ⟨i,j,ij,rfl,rfl⟩ ⟨k,l,kl,rfl,rfl⟩
    simpa only [Apart,inside,m.lt] using h.plane ij kl

theorem Placed.map {w e f} (h : Placed w P e) (m : Strict f) :
    Placed (fun i => (w i).map f) (lift f P) e := by
  cases e with
  | turn op i j =>
    intro ne
    obtain ⟨k,p,u,v⟩ := h ne
    exact ⟨⟨m k.1,m k.2⟩,p,⟨_,_,u,rfl,rfl⟩,⟨_,_,v,rfl,rfl⟩⟩
  | change d i j =>
    obtain ⟨p,k,u,v⟩ := h
    refine ⟨p,?_,⟨_,_,u,rfl,rfl⟩,⟨_,_,v,rfl,rfl⟩⟩
    simp only [Wall.map,Wall.before,m.lt]
    exact k

theorem Done.map {X w f} (h : Done X w P) (m : Strict f) :
    Done X (fun i => (w i).map f) (lift f P) :=
  ⟨h.clean.map m,fun z => (h.placed z).map m,h.haveWalls⟩

end Morgan.Stack
