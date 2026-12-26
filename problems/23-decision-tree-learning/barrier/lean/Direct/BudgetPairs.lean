import Direct.BudgetTree

/-! One and two-coordinate constraints under a fixed answer. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type}

abbrev Pos (I J : Type) := Sum I (J × Bool)

def goals (S : Finset I) (T : Finset J) (x : Pos I J → Bool) : Prop :=
  (∀ i ∈ S, x (.inl i) = true) ∧
  (∀ j ∈ T, ∃ b, x (.inr (j,b)) = true)

def pays (w : I → ℕ) : Pos I J → ℕ
  | .inl i => w i
  | .inr _ => 0

variable [DecidableEq I] [DecidableEq J]

theorem single_off (x : Pos I J → Bool) (S : Finset I) (T : Finset J) (i : I) :
    goals S T (Function.update x (.inl i) true) ↔ goals (S.erase i) T x := by
  unfold goals
  constructor
  · rintro ⟨s,t⟩
    constructor
    · intro k hk
      obtain ⟨ne,m⟩ := mem_erase.mp hk
      simpa [Function.update_apply, ne] using s k m
    · intro j hj
      simpa using t j hj
  · rintro ⟨s,t⟩
    constructor
    · intro k hk
      by_cases e : k = i
      · subst k
        exact Function.update_self ..
      simpa [Function.update_apply, e] using s k (mem_erase.mpr ⟨e,hk⟩)
    · intro j hj
      simpa using t j hj

def pin_pair (x : Pos I J → Bool) (j : J) (b a : Bool) :=
  Function.update (Function.update x (.inr (j,!b)) true) (.inr (j,b)) a

theorem pair_off (x : Pos I J → Bool) (S : Finset I) (T : Finset J)
    (j : J) (b a : Bool) :
    goals S T (pin_pair x j b a) ↔ goals S (T.erase j) x := by
  unfold goals pin_pair
  constructor
  · rintro ⟨s,t⟩
    constructor
    · intro i hi
      simpa using s i hi
    · intro q hq
      obtain ⟨ne,m⟩ := mem_erase.mp hq
      simpa [Function.update_apply, ne] using t q m
  · rintro ⟨s,t⟩
    constructor
    · intro i hi
      simpa using s i hi
    · intro q hq
      by_cases e : q = j
      · subst q
        refine ⟨!b,?_⟩
        cases b <;> simp [Function.update_apply]
      simpa [Function.update_apply, e] using t q (mem_erase.mpr ⟨e,hq⟩)

omit [DecidableEq I] [DecidableEq J] in
theorem goals_leaf (d : Bool) (S : Finset I) (T : Finset J)
    (h : ∀ x, d = true ↔ goals S T x) : S = ∅ ∧ T = ∅ := by
  have eq : d = true := (h fun _ => true).mpr ⟨fun _ _ => rfl, fun _ _ => ⟨true,rfl⟩⟩
  obtain ⟨s,t⟩ := (h fun _ => false).mp eq
  constructor
  · apply Finset.eq_empty_of_forall_not_mem
    intro i hi
    cases s i hi
  apply Finset.eq_empty_of_forall_not_mem
  intro j hj
  obtain ⟨b,e⟩ := t j hj
  cases e

end Direct.Budget
