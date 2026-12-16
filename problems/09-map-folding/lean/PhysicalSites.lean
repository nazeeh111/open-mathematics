import Located

/-! The physical end paths as a condition solely on cell indices. -/

namespace ThreeRows.Transmission
open Ports

def Contact (Q : Test) (a b : Nat) :=
  ∃ e ∈ Q.edges, e.a = a ∧ e.b = b

def Touches (q : Arrow) (e : Edge) :=
  e = (q.a,q.b) ∨ e = (q.b,q.a)

def CoversPair (Q : Test) (e g : Edge) :=
  ∃ x ∈ Q.edges, ∃ y ∈ Q.edges,
    x.page = y.page ∧ Touches x e ∧ Touches y g ∧
    x.a < Q.size ∧ x.b < Q.size ∧ y.a < Q.size ∧ y.b < Q.size ∧
    x.a ≠ y.a ∧ x.a ≠ y.b ∧ x.b ≠ y.a ∧ x.b ≠ y.b

def CoversLists (Q : Test) (s t : List Edge) :=
  ∀ e ∈ s, ∀ g ∈ t, CoversPair Q e g

structure BoundarySites (Q : Test) (f : Program) (a : Readings) : Prop where
  outer : ∀ i, i < f.p →
    Contact Q (a 0 i 20) (a 1 i 0) ∧ Contact Q (a f.K i 20) (a (f.K+1) i 0)
  paths : ∀ i j, i+1 < f.p → j+1 < f.p → i ≠ j → i%2 = j%2 →
    let side := i%2 == 1
    let s := pageEdges f a side i
    let t := pageEdges f a side j
    CoversLists Q s.1 t.1 ∧ CoversLists Q s.2 t.2

variable {Q : Test} {r : Rank}

theorem Contact.below {a b} (c : Contact Q a b) (h : Realizes Q r) : r a < r b := by
  rcases c with ⟨e,he,rfl,rfl⟩
  exact h.arrows _ he

private theorem left_swap {a b c d} (h : EvenPair (a,b) (c,d)) : EvenPair (b,a) (c,d) := by
  unfold EvenPair at *
  simp only [mix, parity, Bool.xor_false] at *
  rw [Bool.xor_comm]
  exact h

private theorem right_swap {a b c d} (h : EvenPair (a,b) (c,d)) : EvenPair (a,b) (d,c) := by
  unfold EvenPair at *
  simp only [mix, parity, Bool.xor_false] at *
  rw [Bool.xor_comm (decide (a < d)), Bool.xor_comm (decide (b < d))]
  exact h

theorem CoversPair.even {e g} (c : CoversPair Q e g) (h : Realizes Q r) :
    EvenPair (ranks r e) (ranks r g) := by
  obtain ⟨x,hx,y,hy,p,tx,ty,xa,xb,ya,yb,ac,ad,bc,bd⟩ := c
  have w := (even_iff (h.arrows _ hx) (h.arrows _ hy)
    (h.distinct _ _ xa ya ac) (h.distinct _ _ xa yb ad)
    (h.distinct _ _ xb ya bc) (h.distinct _ _ xb yb bd)).mpr
    ⟨h.page _ hx _ hy p,h.page _ hy _ hx p.symm⟩
  rcases tx with rfl|rfl <;> rcases ty with rfl|rfl
  · exact w
  · exact right_swap w
  · exact left_swap w
  · exact left_swap (right_swap w)

theorem CoversLists.even {s t} (p : CoversLists Q s t) (h : Realizes Q r) :
    separate (s.map (ranks r)) (t.map (ranks r)) := by
  intro e he g hg
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
  exact (p x hx y hy).even h

variable {f : Program} {a : Readings}

private theorem book_image (r : Rank) (start : Edge) (l : List Edge) :
    book (ranks r start) (l.map (ranks r)) =
      ((book start l).1.map (ranks r), (book start l).2.map (ranks r)) := by
  induction l generalizing start with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨u,v⟩
    rw [List.map_cons, book, book]
    change ((_,_) :: (_,_) :: (book (ranks r (u,v)) (t.map (ranks r))).2,
      (book (ranks r (u,v)) (t.map (ranks r))).1) = _
    rw [ih]
    rfl

private theorem page_image (r : Rank) (f : Program) (a : Readings) (left : Bool) (i : Nat) :
    pageEdges f (readCells r a) left i =
      ((pageEdges f a left i).1.map (ranks r), (pageEdges f a left i).2.map (ranks r)) := by
  have hl : legs f (readCells r a) left i = (legs f a left i).map (ranks r) := by
    cases left <;> rfl
  have he : (port f (readCells r a) left i, port f (readCells r a) left (i+1)) =
      ranks r (port f a left i,port f a left (i+1)) := by cases left <;> rfl
  unfold pageEdges
  rw [hl, he, book_image]

theorem BoundarySites.observe (x : BoundarySites Q f a) (h : Realizes Q r) :
    Boundary f (readCells r a) := by
  constructor
  · intro i hi
    exact ⟨(x.outer i hi).1.below h, (x.outer i hi).2.below h⟩
  · intro i j hi hj ne eq
    obtain ⟨p,q⟩ := x.paths i j hi hj ne eq
    simp only [page_image]
    exact ⟨p.even h,q.even h⟩

theorem observed_of_stack {n : Nat} (hn : 0 < n) (m : MapFolding.Assignment n)
    (locates : Located (Physical.problem m) f a)
    (boundary : BoundarySites (Physical.problem m) f a)
    (flat : ∃ o, MapFolding.ValidStack m o) :
    ∃ r, Atlas f (readCells r a) ∧ Boundary f (readCells r a) := by
  obtain ⟨r,h⟩ := Physical.from_stack hn m flat
  exact ⟨r,locates.atlas h,boundary.observe h⟩

end ThreeRows.Transmission
