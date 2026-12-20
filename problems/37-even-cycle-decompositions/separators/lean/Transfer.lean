import Join

/-!
The four possible odd triangle weights are 001, 010, 100, 111, indexed
in this order. The shared vertex at a K5 node is coordinate zero.
-/
namespace Triples
abbrev Face := Fin 4
abbrev Corner := Fin 3

def bit (x : Face) (a : Corner) : Bool :=
  decide (x.val + a.val = 2 ∨ x.val = 3)

structure Profile where
  turns : Face → Prop
  link : Corner → Bool → Prop

def Profile.Available (p : Profile) (x : Face) : Prop :=
  p.turns x ∧ ∀ i, p.link i (bit x i)
def Profile.Rich (p : Profile) : Prop :=
  ∃ x y, x ≠ y ∧ p.Available x ∧ p.Available y

/-- Lower bounds on turns from the K5 table. -/
def three (x y : Face) : Bool :=
  decide (y.val < 2 ∨ (x.val ≥ 2 ∧ y.val ≥ 2 ∧ x ≠ y))

def two (x : Face) (i : Corner) (b : Bool) : Bool :=
  if i.val = 0 then b == bit x 0 else
  decide (x.val < 2) || (b == bit x i)

/-- A list of lower bounds is valid for an actual open graph. -/
def Table (p : Profile) (x : Face) : Prop :=
  (∀ y, three x y = true → p.turns y) ∧
  ∀ i b, two x i b = true → p.link i b

def supported (x y a : Face) : Bool :=
  (three x a || three y a) &&
    ([0,1,2] : List Corner).all (fun i => two x i (bit a i) || two y i (bit a i))

def start (x y : Face) : Face :=
  if x.val < 2 ∨ y.val < 2 then 0 else 2
def stop (x y : Face) : Face :=
  if x.val < 2 ∨ y.val < 2 then 1 else 3

private theorem tableCheck : ∀ x y : Face, x ≠ y →
    start x y ≠ stop x y ∧ supported x y (start x y) = true ∧
    supported x y (stop x y) = true := by decide +kernel

private theorem take {x y a : Face} {p : Profile} (u : Table p x) (v : Table p y)
    (h : supported x y a = true) : p.Available a := by
  obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨(Bool.or_eq_true_iff.mp r).elim (u.1 a) (v.1 a),?_⟩
  intro i
  have m : i ∈ ([0,1,2] : List Corner) := (show ∀ j : Corner,
    j ∈ ([0,1,2] : List Corner) by decide) i
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp s i m)).elim
    (u.2 i _) (v.2 i _)

theorem five {p q : Profile} (h : p.Rich) (rows : ∀ x, p.Available x → Table q x) :
    q.Rich := by
  obtain ⟨x,y,ne,u,v⟩ := h
  obtain ⟨d,r,s⟩ := tableCheck x y ne
  exact ⟨_,_,d,take (rows _ u) (rows _ v) r,take (rows _ u) (rows _ v) s⟩

/-- Inclusion of offers. -/
def Below (p q : Profile) : Prop :=
  (∀ t, p.turns t → q.turns t) ∧ ∀ i b, p.link i b → q.link i b

theorem inheritAvail {p q : Profile} {x : Face} (h : Below p q) (v : p.Available x) :
    q.Available x := ⟨h.1 x v.1, fun i => h.2 i _ (v.2 i)⟩

/-- Ordinary nodes are tested for all choices of the available triangles
of the children. Inclusion models the signed substitution proved in
the manuscript. The exceptional node uses the verified table separately. -/
inductive Built : Profile → Prop where
  | leaf {p} (input : p.Rich) : Built p
  | star {p} {n : Nat} (children : Fin n → Profile)
    (ih : ∀ i, Built (children i))
    (localTest : ∀ u : Fin n → Face, (∀ i, (children i).Available (u i)) →
      ∃ v : Profile, v.Rich ∧ Below v p) : Built p
  | clique {p q} (child : Built p)
    (rows : ∀ x, p.Available x → Table q x) : Built q

theorem propagate {p : Profile} (h : Built p) : p.Rich := by
  induction h with
  | leaf h => exact h
  | clique _ rows ih => exact five ih rows
  | star children _ localTest ih =>
    have one (i) : ∃ x, (children i).Available x := by
      obtain ⟨x,_,_,a,_⟩ := ih i
      exact ⟨x,a⟩
    obtain ⟨u,hu⟩ := Classical.axiomOfChoice one
    obtain ⟨v,⟨x,y,d,b,c⟩,inc⟩ := localTest u hu
    exact ⟨x,y,d,inheritAvail inc b,inheritAvail inc c⟩

variable {V E : Type} (g : Graph V E)
def Models (s : Part E) (a b c : V) (p : Profile) : Prop :=
  ∀ x, p.Available x → g.Offers s a b c (bit x 0) (bit x 1) (bit x 2)

theorem assemble {g : Graph V E} {s t : Part E} {a b c : V} {p q : Profile}
    (d : g.Boundary s t a b c) (L : Built p) (R : Built q)
    (l : Models g s a b c p) (r : Models g t a b c q) :
    g.Decomposed (union s t) := by
  obtain ⟨x,_,_,h,_⟩ := propagate L
  obtain ⟨y,_,_,k,_⟩ := propagate R
  exact Graph.close d (l _ h) (r _ k)

end Triples
