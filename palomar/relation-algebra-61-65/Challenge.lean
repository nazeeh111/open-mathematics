module

public section

/-!
# A representation of a 4-atom relation algebra on fewer than 27 points

Atom 0 is the identity. Composition of the three diversity atoms is the
Boolean operation `allowed`: the diversity cycle 1·1 = 3 and its permutations
are the only forbidden products. `Representation` is a Boolean-algebra
homomorphism of subsets of atoms into binary relations that preserves
identity, converse, and this composition.

The compared theorem is only the existence of some carrier with strictly
fewer than 27 points. It does not identify the table with Atkins' algebra
61₆₅, and it does not claim that 21 is minimal.
-/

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

theorem smaller_than_27 :
    ∃ n : Nat, n < 27 ∧ ∃ f : Element → Relation (Fin n), Representation f := by
  sorry

end RA6165
