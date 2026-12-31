import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Arithmetic of coalescing cuts

These are local algebraic facts about the four-way product. Their use
requires geometric proofs that the markers really have the stated order
and that the old differences transport independently where required.
-/

namespace PalletLoading.CorridorProducts
open Finset

/-- A single coalescence. The unchanged transverse jump is v. -/
theorem one_cut (a b c v : ℤ) (below : 0 ≤ (b-a)*v) (above : 0 ≤ (c-b)*v) :
    0 ≤ (c-a)*v := by
  rw [show c-a = b-a+(c-b) by omega, Int.add_mul]
  omega

private theorem nonnegSum {A : Type*} (s : Finset A) (f : A → ℤ)
    (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have left := h a (mem_insert_self a s)
    have right := ih (fun b hb => h b (mem_insert_of_mem hb))
    omega

/-- At the crossing of different coalescences, horizontal jumps must be
    independent of the column boundary and vertical jumps independent
    of the row boundary. The two-by-two case needs four old products. -/
theorem independent_cuts {A B : Type*} (rows : Finset A) (cols : Finset B)
    (h : A → ℤ) (v : B → ℤ)
    (old : ∀ i ∈ rows, ∀ j ∈ cols, 0 ≤ h i * v j) :
    0 ≤ (∑ i ∈ rows, h i) * (∑ j ∈ cols, v j) := by
  rw [Finset.sum_mul]
  apply nonnegSum
  intro i hi
  rw [Finset.mul_sum]
  exact nonnegSum _ _ (old i hi)

/-- A triple of positions in the transverse direction, recorded in
    predecessor, deleted target, successor order. -/
structure Triple where
  first : ℕ
  mid : ℕ
  last : ℕ
  before : first ≠ mid
  after : last ≠ mid

def Triple.up (t : Triple) := t.first < t.mid ∧ t.mid < t.last
def Triple.down (t : Triple) := t.last < t.mid ∧ t.mid < t.first

/-- After coalescence a neighbor contributes one exactly when it
    precedes the deleted position in the transverse order. -/
def Triple.jump (t : Triple) : ℤ :=
  (if t.last < t.mid then 1 else 0) - (if t.first < t.mid then 1 else 0)

def blocked (r c : Triple) := (r.up ∧ c.down) ∨ (r.down ∧ c.up)

/-- This calculation also handles a local maximum or minimum, for
    which the two new marker bits coincide. -/
theorem jump_sign (t : Triple) :
    -1 ≤ t.jump ∧ t.jump ≤ 1 ∧ (t.jump = -1 ↔ t.up) ∧ (t.jump = 1 ↔ t.down) := by
  have left := t.before
  have right := t.after
  by_cases a : t.first < t.mid <;> by_cases b : t.last < t.mid <;>
    simp [Triple.jump, Triple.up, Triple.down, a, b] <;> omega

private theorem signs (a b : ℤ) (al : -1 ≤ a) (ah : a ≤ 1) (bl : -1 ≤ b) (bh : b ≤ 1) :
    0 ≤ a*b ↔ ¬ ((a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)) := by
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

/-- The new product at the two cuts of a single deleted target is
    legal exactly when the two incident triples are not oppositely
    monotone. This is the local test used to omit blocked unit edges. -/
theorem same_target (r c : Triple) : 0 ≤ r.jump * c.jump ↔ ¬ blocked r c := by
  obtain ⟨rl, rh, ru, rd⟩ := jump_sign r
  obtain ⟨cl, ch, cu, cd⟩ := jump_sign c
  rw [signs _ _ rl rh cl ch, ru, rd, cu, cd]
  rfl

/-- Simultaneous complementation of the marker bits negates both
    differences and preserves their product. -/
theorem complement (a b c d : ℤ) :
    ((1-b)-(1-a))*((1-d)-(1-c)) = (b-a)*(d-c) := by
  rw [show 1-b-(1-a) = -(b-a) by omega, show 1-d-(1-c) = -(d-c) by omega,
    neg_mul_neg]

#print axioms one_cut
#print axioms independent_cuts
#print axioms jump_sign
#print axioms same_target
#print axioms complement

end PalletLoading.CorridorProducts

