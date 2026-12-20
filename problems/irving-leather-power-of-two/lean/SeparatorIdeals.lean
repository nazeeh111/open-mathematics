import Separator
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Relation

/-!
# Ideals at a partial crossing

X and Y are the events before and after the crossing in one half.
A and I are its active and idle lines. A mixed event can touch an
arbitrary nonempty set of active lines in either half. The relations
inside X and Y need not have a specified presentation.
-/
namespace IrvingLeather.Separator

open Finset IrvingLeather.Crossing
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000

structure Side (E A I X Y : Type) where
  event : A → E
  early : X → X → Prop
  late : Y → Y → Prop
  before : X → A ⊕ I → Prop
  after : Y → A ⊕ I → Prop

namespace Side
variable {E A I X Y : Type}
variable (M : Side E A I X Y)

/-- Generators of the order on this half and the common events. -/
inductive Edge : (X ⊕ E ⊕ Y) → (X ⊕ E ⊕ Y) → Prop
  | left (i j) : M.early i j → Edge (.inl i) (.inl j)
  | right (i j) : M.late i j → Edge (.inr (.inr i)) (.inr (.inr j))
  | into (i a) : M.before i (.inl a) → Edge (.inl i) (.inr (.inl (M.event a)))
  | out (a j) : M.after j (.inl a) → Edge (.inr (.inl (M.event a))) (.inr (.inr j))
  | across (i j l) : M.before i l → M.after j l → Edge (.inl i) (.inr (.inr j))

/-- S is the set of omitted mixed events. Both components of p
record selected events. -/
def chosen (S : Finset E) (p : Finset X × Finset Y) : (X ⊕ E ⊕ Y) → Prop
  | .inl i => i ∈ p.1
  | .inr (.inl e) => e ∉ S
  | .inr (.inr j) => j ∈ p.2

def ideal (S : Finset E) (p : Finset X × Finset Y) : Prop :=
  ∀ i j, Relation.TransGen M.Edge i j → chosen S p j → chosen S p i

/-- The first component of q is now omitted. Its support must be
disjoint from the support of the selected later events. -/
def compatible (T : Finset A) (q : Finset X × Finset Y) : Prop :=
  (∀ i j, M.early i j → i ∈ q.1 → j ∈ q.1) ∧
  (∀ i j, M.late i j → j ∈ q.2 → i ∈ q.2) ∧
  (∀ i a, M.before i (.inl a) → i ∈ q.1 → a ∈ T) ∧
  (∀ j a, M.after j (.inl a) → j ∈ q.2 → a ∉ T) ∧
  (∀ i j l, M.before i l → M.after j l → i ∈ q.1 → j ∈ q.2 → False)

variable [Fintype A] [Fintype X]

def flip (p : Finset X × Finset Y) : Finset X × Finset Y := (p.1ᶜ,p.2)

@[simp] theorem flip_twice (p : Finset X × Finset Y) : flip (flip p) = p := by
  simp [flip]

theorem ideal_iff (S : Finset E) (p : Finset X × Finset Y) :
    M.ideal S p ↔ M.compatible (lines M.event S) (flip p) := by
  simp only [compatible, flip, mem_compl, lines_mem]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact fun i j e hi hj => hi (h _ _ (.single (.left i j e)) hj)
    · exact fun i j e hj => h _ _ (.single (.right i j e)) hj
    · intro i a e hi
      by_contra he
      exact hi (h _ _ (.single (.into i a e)) he)
    · exact fun j a e hj => h _ _ (.single (.out a j e)) hj
    · exact fun i j l f g hi hj => hi (h _ _ (.single (.across i j l f g)) hj)
  · rintro ⟨he,hl,hi,ho,ha⟩
    have step : ∀ i j, M.Edge i j → chosen S p j → chosen S p i := by
      intro i j edge hj
      cases edge with
      | left a b e =>
        change a ∈ p.1
        by_contra h
        exact he a b e h hj
      | right a b e => exact hl a b e hj
      | into a b e =>
        change a ∈ p.1
        by_contra h
        exact hj (hi a b e h)
      | out a b e => exact ho b a e hj
      | across a b l f g =>
        change a ∈ p.1
        by_contra h
        exact ha a b l f g h hj
    intro i j path
    induction path with
    | single e => exact step _ _ e
    | tail _ e ih => exact fun hj => ih (step _ _ e hj)

variable [Fintype Y]
def selection (S : Finset E) : Finset (Finset X × Finset Y) :=
  univ.filter (M.ideal S)

def boundary (T : Finset A) : Finset (Finset X × Finset Y) :=
  univ.filter (M.compatible T)

theorem count (S : Finset E) :
    (M.selection S).card = (M.boundary (lines M.event S)).card := by
  apply card_bij (fun p _ => flip p)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(M.ideal_iff S p).mp (mem_filter.mp hp).2⟩
  · intro p _ q _ h
    simpa using congrArg flip h
  · intro q hq
    refine ⟨flip q,mem_filter.mpr ⟨mem_univ _,(M.ideal_iff S (flip q)).mpr ?_⟩,flip_twice q⟩
    rw [flip_twice]
    exact (mem_filter.mp hq).2

def contribution (T : Finset A) : ℚ := (M.boundary T).card

variable {B J U V : Type} [Fintype E] [Fintype B] [Fintype U] [Fintype V]

/-- Consistency on the mixed events joins the two ideals.
Every generator belongs to one side, so closure under incoming
paths on both sides also implies closure under paths that switch sides. -/
theorem combined (N : Side E B J U V)
    (hm : Function.Surjective M.event) (hn : Function.Surjective N.event)
    {c : ℚ} (hl : ∑ T : Finset A, M.contribution T ^ 2 ≤ c)
    (hr : ∑ T : Finset B, N.contribution T ^ 2 ≤ c) :
    (∑ S : Finset E, (((M.selection S) ×ˢ (N.selection S)).card : ℚ)) ≤ c := by
  simp only [card_product, Nat.cast_mul, M.count, N.count]
  exact crossing hm hn M.contribution N.contribution hl hr

#print axioms ideal_iff
#print axioms count
#print axioms combined
end Side
end
end IrvingLeather.Separator
