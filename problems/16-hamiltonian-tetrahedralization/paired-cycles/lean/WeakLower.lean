import WeakExamples

/-!
Any subfamily of the signed rotations of S and T that recognizes all strict
integer examples (with the two poles fixed as in WeakExamples) needs at
least 21 patterns. This is a lower bound for this particular catalogue.
-/

namespace PairedCycles.Weak.Examples

structure Catalogue where
  useS : Nat → Bool → Bool
  useT : Nat → Bool → Bool

def recognizes (c : Catalogue) (q : Nat → Point) : Bool :=
  ((hitsS (word q)).any fun p => c.useS p.1 p.2) ||
  ((hitsT (word q)).any fun p => c.useT p.1 p.2)

def CoversStrict (c : Catalogue) : Prop :=
  ∀ q : Nat → Point, strict q = true → recognizes c q = true

private def value (b : Bool) : Nat := if b then 1 else 0

/-- Count the two S rotations at i, T with positive sign there, and
T with negative sign at its successor. Every choice is counted once. -/
def costAt (c : Catalogue) (i : Nat) : Nat :=
  value (c.useS i true) + value (c.useS i false) +
  (value (c.useT i true) + value (c.useT ((i+1)%7) false))

def cost (c : Catalogue) : Nat :=
  costAt c 0 + costAt c 1 + costAt c 2 + costAt c 3 +
    costAt c 4 + costAt c 5 + costAt c 6

private def spin (second reverse : Bool) (k i : Nat) : Point :=
  let a := rim second ((k+i)%7)
  if reverse then { a with z := -a.z } else a

private def sExample (i : Nat) (b : Bool) : Nat → Point :=
  spin false b (6-i)

private def tExample (i : Nat) : Nat → Point :=
  spin true false (12-i)

private abbrev SingleS (i : Nat) (b : Bool) : Prop :=
  strict (sExample i b) = true ∧
  hitsS (word (sExample i b)) = [(i,b)] ∧ hitsT (word (sExample i b)) = []

private abbrev PairT (i : Nat) : Prop :=
  strict (tExample i) = true ∧ hitsS (word (tExample i)) = [] ∧
  (hitsT (word (tExample i)) = [(i,true),((i+1)%7,false)] ∨
   hitsT (word (tExample i)) = [((i+1)%7,false),(i,true)])

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

private theorem examples : ∀ i : Nat, i < 7 →
    SingleS i true ∧ SingleS i false ∧ PairT i
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | i+7, h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 7 i) h)

private theorem needS {c : Catalogue} (h : CoversStrict c) {i : Nat} {b : Bool}
    (e : SingleS i b) : value (c.useS i b) = 1 := by
  have h1 := h _ e.1
  unfold recognizes at h1
  rw [e.2.1, e.2.2] at h1
  change (c.useS i b || false || false) = true at h1
  cases t : c.useS i b
  · rw [t] at h1
    contradiction
  · rfl

private theorem needT {c : Catalogue} (h : CoversStrict c) {i : Nat} (e : PairT i) :
    1 ≤ value (c.useT i true) + value (c.useT ((i+1)%7) false) := by
  have h1 := h _ e.1
  unfold recognizes at h1
  rw [e.2.1] at h1
  cases e.2.2 with
  | inl sorted =>
    rw [sorted] at h1
    change (false || (c.useT i true || (c.useT ((i+1)%7) false || false))) = true at h1
    cases a : c.useT i true <;> cases b : c.useT ((i+1)%7) false <;>
      rw [a,b] at h1 <;> first | decide | contradiction
  | inr wrap =>
    rw [wrap] at h1
    change (false || (c.useT ((i+1)%7) false || (c.useT i true || false))) = true at h1
    cases a : c.useT i true <;> cases b : c.useT ((i+1)%7) false <;>
      rw [a,b] at h1 <;> first | decide | contradiction

private theorem charge {c : Catalogue} (h : CoversStrict c) (i : Nat) (lt : i < 7) :
    3 ≤ costAt c i := by
  obtain ⟨u,v,t⟩ := examples i lt
  unfold costAt
  rw [needS h u, needS h v]
  exact Nat.add_le_add_left (needT h t) 2

theorem twentyOne {c : Catalogue} (h : CoversStrict c) : 21 ≤ cost c :=
  Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (charge h 0 (by decide)) (charge h 1 (by decide)))
            (charge h 2 (by decide))) (charge h 3 (by decide)))
        (charge h 4 (by decide))) (charge h 5 (by decide)))
    (charge h 6 (by decide))

end PairedCycles.Weak.Examples
