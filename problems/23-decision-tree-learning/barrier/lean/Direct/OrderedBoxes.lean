import Direct.OrderedTask
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Independent block promises with interleaved tests

One output is required on the product of all local up sets. The opposite
output is required on changing any one of those blocks to its down set.
No labels are required anywhere else. The evaluator sees individual bits.
-/

open Finset Function
open scoped Classical
noncomputable section
namespace Direct.Ordered
variable {I J : Type}
abbrev Boxes (I J : Type) := I → Task J
abbrev Words (I J : Type) := I → Finset J

namespace Tree

def run : Tree (I × J) → Words I J → Prop
  | .leaf b, _ => b
  | .node p l r, x => if p.2 ∈ x p.1 then r.run x else l.run x

/-- Both implications are required independently so that empty
local promises are allowed. -/
def separates (t : Tree (I × J)) (A : Boxes I J) : Prop :=
  (∀ x, (∀ i, (A i).up (x i)) → t.run x) ∧
  ∀ x i, (A i).down (x i) → (∀ k, k ≠ i → (A k).up (x k)) → ¬ t.run x

end Tree

def limit (A : Boxes I J) (p : I × J) (b : Prop) : Boxes I J :=
  update A p.1 ((A p.1).pin p.2 b)

theorem shrink_up {A : Boxes I J} {p : I × J} {b : Prop} {i : I} {x : Finset J}
    (h : (limit A p b i).up x) : (A i).up x := by
  by_cases hi : i = p.1
  · subst i
    rw [limit, update_self] at h
    exact h.1
  · simpa [limit,hi] using h

theorem shrink_down {A : Boxes I J} {p : I × J} {b : Prop} {i : I} {x : Finset J}
    (h : (limit A p b i).down x) : (A i).down x := by
  by_cases hi : i = p.1
  · subst i
    rw [limit, update_self] at h
    exact h.1
  · simpa [limit,hi] using h

theorem fixed {A : Boxes I J} {p : I × J} {b : Prop} {x : Words I J}
    (h : (limit A p b p.1).up (x p.1) ∨ (limit A p b p.1).down (x p.1)) :
    p.2 ∈ x p.1 ↔ b := by
  rw [limit, update_self] at h
  exact h.elim (fun g => g.2) (fun g => g.2)

theorem subproblem {p : I × J} {l r : Tree (I × J)} {A : Boxes I J}
    (ok : (Tree.node p l r).separates A) (b : Prop) :
    (if b then r else l).separates (limit A p b) := by
  have same (x : Words I J)
      (h : (limit A p b p.1).up (x p.1) ∨ (limit A p b p.1).down (x p.1)) :
      (if b then r else l).run x ↔ (Tree.node p l r).run x := by
    by_cases t : b <;> simp [Tree.run,fixed h,t]
  constructor
  · intro x hx
    exact (same x (.inl (hx p.1))).mpr (ok.1 x (fun i => shrink_up (hx i)))
  · intro x i hd hu
    have h : (limit A p b p.1).up (x p.1) ∨ (limit A p b p.1).down (x p.1) := by
      by_cases e : p.1 = i
      · exact .inr (e.symm ▸ hd)
      · exact .inl (hu _ e)
    exact mt (same x h).mp (ok.2 _ _ (shrink_down hd) (fun k ne => shrink_up (hu k ne)))

variable [Fintype J]

theorem active {A : Boxes I J} (up : ∀ i, (A i).price ≠ 0)
    (large : ∃ i, 1 < (A i).price) (b : Prop) :
    ¬ (Tree.leaf b).separates A := by
  intro ok
  choose x hx using fun i => Task.left_nonempty (up i)
  obtain ⟨i,hi⟩ := large
  obtain ⟨a,ha⟩ := Task.right_nonempty hi
  have yes : b := ok.1 x hx
  apply ok.2 (update x i a) i _ _ yes
  · simpa only [update_self] using ha
  · intro k ne
    simpa only [update_of_ne ne] using hx k

theorem limit_cost (A : Boxes I J) (p : I × J) (b : Prop) (i : I) :
    (limit A p b i).price ≤ (A i).price := by
  by_cases hi : i = p.1
  · subst i
    rw [limit,update_self]
    exact Task.smaller _ _ _
  · simp [limit,hi]

variable [Fintype I]

def volume (A : Boxes I J) : ℕ := ∏ i, (A i).price

theorem separate_slot (A : Boxes I J) (i : I) :
    (A i).price * (∏ u ∈ univ.erase i, (A u).price) = volume A :=
  mul_prod_erase univ (fun u => (A u).price) (mem_univ i)

theorem volume_cut (A : Boxes I J) (p : I × J) (b : Prop) :
    volume (limit A p b) =
      ((A p.1).pin p.2 b).price * (∏ i ∈ univ.erase p.1, (A i).price) := by
  rw [← separate_slot (limit A p b) p.1]
  unfold limit
  rw [update_self]
  exact congrArg _ (prod_congr rfl (fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]))

theorem subadditive (A : Boxes I J) (p : I × J) :
    volume A ≤ volume (limit A p False) + volume (limit A p True) := by
  rw [volume_cut,volume_cut,← Nat.add_mul,← separate_slot A p.1]
  exact Nat.mul_le_mul_right _ (Task.split _ _)

theorem free_slot {A : Boxes I J} {i : I} (zero : (A i).price = 0) : volume A = 0 := by
  rw [← separate_slot A i,zero,Nat.zero_mul]

theorem one_left {A : Boxes I J} {R : ℕ} (bound : ∀ i, (A i).price ≤ R)
    (nz : ∀ i, (A i).price ≠ 0) {j : I}
    (h : ∀ i, i ≠ j → ¬ 1 < (A i).price) : volume A ≤ R := by
  have e : (∏ i ∈ univ.erase j, (A i).price) = 1 := by
    refine prod_eq_one (fun i hi => ?_)
    have low := h i (mem_erase.mp hi).1
    have pos := nz i
    omega
  rw [← separate_slot A j,e,Nat.mul_one]
  exact bound _

end Direct.Ordered
