module

public section

namespace RA6165

abbrev Atom := Fin 4

/-- Atom 0 is identity. The diversity cycle 113 and its permutations are forbidden. -/
def allowed (a b c : Atom) : Bool :=
  let av := a.val
  let bv := b.val
  let cv := c.val
  if av == 0 then bv == cv
  else if bv == 0 then av == cv
  else if cv == 0 then av == bv
  else !((av == 3 && bv == 1 && cv == 1) ||
         (av == 1 && bv == 3 && cv == 1) ||
         (av == 1 && bv == 1 && cv == 3))

abbrev Element := Atom → Prop
abbrev Relation (V : Type) := V → V → Prop

def product (s t : Element) : Element :=
  fun c => ∃ a b, s a ∧ t b ∧ allowed a b c = true

def represent {V : Type} (color : V → V → Atom) (s : Element) : Relation V :=
  fun x y => s (color x y)

/-- The table on atoms, with both directions checked for every ordered pair. -/
structure Valid {V : Type} (color : V → V → Atom) : Prop where
  identity : ∀ x y, color x y = 0 ↔ x = y
  symmetric : ∀ x y, color x y = color y x
  onto : ∀ a, ∃ x y, color x y = a
  composition : ∀ x y a b, allowed a b (color x y) = true ↔
    ∃ z, color x z = a ∧ color z y = b

/-- The map preserves the Boolean operations, identity, converse, and composition. -/
structure Representation {V : Type} (f : Element → Relation V) : Prop where
  injective : ∀ {s t}, f s = f t → s = t
  empty : ∀ x y, ¬ f (fun _ => False) x y
  universal : ∀ x y, f (fun _ => True) x y
  union : ∀ s t x y, f (fun a => s a ∨ t a) x y ↔ f s x y ∨ f t x y
  intersection : ∀ s t x y, f (fun a => s a ∧ t a) x y ↔ f s x y ∧ f t x y
  complement : ∀ s x y, f (fun a => ¬ s a) x y ↔ ¬ f s x y
  identity : ∀ x y, f (fun a => a = 0) x y ↔ x = y
  converse : ∀ s x y, f s x y ↔ f s y x
  composition : ∀ s t x y, f (product s t) x y ↔ ∃ z, f s x z ∧ f t z y

theorem representation_of_valid {V : Type} {color : V → V → Atom}
    (h : Valid color) : Representation (represent color) where
  injective := by
    intro s t hst
    funext a
    obtain ⟨x, y, hxy⟩ := h.onto a
    have heq := congrFun (congrFun hst x) y
    change s (color x y) = t (color x y) at heq
    simpa only [hxy] using heq
  empty := by intro x y hx; exact hx
  universal := by intro x y; trivial
  union := by intros; rfl
  intersection := by intros; rfl
  complement := by intros; rfl
  identity := h.identity
  converse := by
    intro s x y
    change s (color x y) ↔ s (color y x)
    rw [h.symmetric x y]
  composition := by
    intro s t x y
    change (∃ a b, s a ∧ t b ∧ allowed a b (color x y) = true) ↔
      ∃ z, s (color x z) ∧ t (color z y)
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      obtain ⟨z, hz₁, hz₂⟩ := (h.composition x y a b).mp hab
      exact ⟨z, hz₁ ▸ ha, hz₂ ▸ hb⟩
    · rintro ⟨z, hs, ht⟩
      exact ⟨color x z, color z y, hs, ht, (h.composition x y _ _).mpr ⟨z, rfl, rfl⟩⟩

abbrev Vertex := Fin 21

/-- In the label 7i+a, the coordinates are (i,a) in C₇ ⋊ C₃. -/
def difference (x y : Vertex) : Vertex :=
  let i := x.val / 7
  let j := y.val / 7
  let a := x.val % 7
  let b := y.val % 7
  let k := (3 + j - i) % 3
  let c := (2 ^ ((3 - i) % 3) * (7 + b - a)) % 7
  ⟨7 * k + c, by omega⟩

def palette : Vector Atom 21 :=
  #v[0, 2, 3, 2, 2, 3, 2, 3, 2, 3, 2, 3, 1, 1, 3, 1, 2, 2, 1, 3, 3]

def color21 (x y : Vertex) : Atom :=
  palette.get (difference x y)

set_option warn.classDefReducibility false in
private def decidableExistsFin : ∀ {n : Nat} (p : Fin n → Prop) [DecidablePred p],
    Decidable (∃ i, p i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => i.elim0)
  | n + 1, p, _ =>
    letI := decidableExistsFin (n := n) (fun i => p i.succ)
    decidable_of_iff' (p 0 ∨ ∃ i : Fin n, p i.succ) Fin.exists_fin_succ

attribute [local instance] decidableExistsFin

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem valid21 : Valid color21 where
  identity := by decide
  symmetric := by decide
  onto := by decide
  composition := by decide

theorem representation21 : Representation (represent color21) :=
  representation_of_valid valid21

theorem smaller_than_27 :
    ∃ n : Nat, n < 27 ∧ ∃ f : Element → Relation (Fin n), Representation f :=
  ⟨21, by decide, represent color21, representation21⟩


end RA6165
