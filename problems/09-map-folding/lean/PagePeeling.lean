import Std

namespace MapFolding.PagePeeling

/-- Positions in a candidate schedule. Unmatched positions are their own mates. -/
def Separated (mate : Nat → Nat) : Prop :=
  ∀ a b, ¬ (a < b ∧ b < mate a ∧ mate a < mate b)

/-- From an event, move to the other endpoint of its object or backwards
along an actual precedence.  Object-level strong connectivity gives such
walks between any two events of the component. -/
inductive Backward (mate : Nat → Nat) (before : Nat → Nat → Prop) : Nat → Prop
  | first : Backward mate before 0
  | paired {x} : Backward mate before x → Backward mate before (mate x)
  | prior {x y} : Backward mate before x → before y x → Backward mate before y

theorem closed_first_interval {mate : Nat → Nat} (inv : ∀ i, mate (mate i) = i)
    (legal : Separated mate) {i : Nat} (inside : i ≤ mate 0) : mate i ≤ mate 0 := by
  by_cases atFirst : i = 0
  · simp [atFirst]
  by_cases atMate : i = mate 0
  · simp [atMate,inv]
  have exclusion := legal 0 i
  omega

theorem outermost {mate : Nat → Nat} {before : Nat → Nat → Prop}
    (inv : ∀ i, mate (mate i) = i) (legal : Separated mate)
    (forward : ∀ x y, before x y → x < y) {last : Nat}
    (bounded : mate 0 ≤ last) (path : Backward mate before last) : mate 0 = last := by
  have stays {v} (walk : Backward mate before v) : v ≤ mate 0 := by
    induction walk with
    | first => omega
    | paired _ ih => exact closed_first_interval inv legal ih
    | prior _ e ih => have h := forward _ _ e; omega
  exact Nat.le_antisymm bounded (stays path)

end MapFolding.PagePeeling
