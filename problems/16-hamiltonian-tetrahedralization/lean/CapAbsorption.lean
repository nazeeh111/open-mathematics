import Std

/-! The abstract face contacts used to absorb a child cycle after removing the
two cap owners. Old cells are named by their positions along the host prefix,
opened child cycle, and host suffix. Either host segment may be empty. -/
namespace CapAbsorption

/-- The shared cap-side cell is first. In the strict move there is one extra
cell at the child-only side before the host-only exit; the flat switch has
only the shared and exit cells. -/
inductive Cell (left child extra right : Nat) where
  | before : Fin left → Cell left child extra right
  | shared : Cell left child extra right
  | inside : Fin child → Cell left child extra right
  | bridge : Fin extra → Cell left child extra right
  | exitCell : Cell left child extra right
  | after : Fin right → Cell left child extra right
  deriving DecidableEq

variable {l k e r : Nat}

/-- A subrelation of oriented dual adjacency, listing only supplied contacts.
The edge at the far end of the child uses the child-only cell in the strict
move and the exit cell in the flat move. -/
def Contact : Cell l k e r → Cell l k e r → Prop
  | .before i, .before j => i.val + 1 = j.val
  | .before i, .shared => i.val + 1 = l
  | .shared, .inside j => j.val = 0
  | .inside i, .inside j => i.val + 1 = j.val
  | .inside i, .bridge j => i.val + 1 = k ∧ j.val = 0
  | .inside i, .exitCell => i.val + 1 = k ∧ e = 0
  | .bridge i, .exitCell => i.val + 1 = e
  | .exitCell, .after j => j.val = 0
  | .after i, .after j => i.val + 1 = j.val
  | _, _ => False

def position : Cell l k e r → Nat
  | .before i => i.val
  | .shared => l
  | .inside i => l + 1 + i.val
  | .bridge i => l + 1 + k + i.val
  | .exitCell => l + 1 + k + e
  | .after i => l + 2 + k + e + i.val

/-- A bijective ranking onto all positions of an interval with contacts
between consecutive cells. -/
structure Spanning {α : Type} (n : Nat) (rank : α → Nat) (adj : α → α → Prop) : Prop where
  bounded : ∀ x, rank x < n
  injective : ∀ x y, rank x = rank y → x = y
  covers : ∀ i, i < n → ∃ x, rank x = i
  follows : ∀ x y, rank x + 1 = rank y → adj x y

private theorem position_spans (hk : 0 < k) (he : e ≤ 1) :
    Spanning (l + k + e + r + 2) (@position l k e r) Contact := by
  constructor
  · intro x
    cases x <;> simp only [position] <;> omega
  · intro x y h
    cases x <;> cases y <;> simp_all [position, Fin.ext_iff] <;> omega
  · intro i hi
    by_cases a : i < l
    · exact ⟨.before ⟨i,a⟩, rfl⟩
    by_cases b : i = l
    · exact ⟨.shared,b.symm⟩
    by_cases c : i < l + 1 + k
    · exact ⟨.inside ⟨i-(l+1), by omega⟩, by simp only [position]; omega⟩
    by_cases d : i < l + 1 + k + e
    · exact ⟨.bridge ⟨i-(l+1+k), by omega⟩, by simp only [position]; omega⟩
    by_cases f : i = l + 1 + k + e
    · exact ⟨.exitCell, f.symm⟩
    exact ⟨.after ⟨i-(l+2+k+e), by omega⟩, by simp only [position]; omega⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [position, Contact] <;> omega

theorem strict_splice (l k r : Nat) (hk : 0 < k) :
    Spanning (l + k + 1 + r + 2) (@position l k 1 r) Contact :=
  position_spans hk (by decide)

theorem flat_splice (l k r : Nat) (hk : 0 < k) :
    Spanning (l + k + 0 + r + 2) (@position l k 0 r) Contact :=
  position_spans hk (by decide)

end CapAbsorption

#print axioms CapAbsorption.strict_splice
#print axioms CapAbsorption.flat_splice
