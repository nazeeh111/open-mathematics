import Barrier.Proof

open Finset
open scoped BigOperators

namespace UniformBarrier

abbrev Padded (I X : Type) := I ⊕ Option X

variable {I X : Type}

/-- Split the padded cube into the balancing bit, the unused input
coordinates, and the original cube. -/
def extendInput (z : Bool) (d : Input X) (x : Input I) : Input (Padded I X)
  | .inl i => x i
  | .inr none => z
  | .inr (some i) => d i

def paddedEquiv (I X : Type) : ((Bool × Input X) × Input I) ≃ Input (Padded I X) where
  toFun a := extendInput a.1.1 a.1.2 a.2
  invFun y := ((y (.inr none), fun i => y (.inr (some i))), fun i => y (.inl i))
  left_inv _ := rfl
  right_inv y := by
    funext i
    rcases i with i | (_ | i) <;> rfl

def balanced (X : Type) (f : Input I → Bool) (y : Input (Padded I X)) : Bool :=
  f (fun i => y (.inl i)) != y (.inr none)

def Tree.onSlice (z : Bool) (d : Input X) : Tree (Padded I X) → Tree I
  | .leaf label => .leaf (label != z)
  | .ask (.inl i) left right => .ask i (left.onSlice z d) (right.onSlice z d)
  | .ask (.inr j) left right =>
    if j.elim z d then right.onSlice z d else left.onSlice z d

def Tree.padded (X : Type) (z : Bool) : Tree I → Tree (Padded I X)
  | .leaf label => .leaf (label != z)
  | .ask i left right => .ask (.inl i) (left.padded X z) (right.padded X z)

theorem Tree.slice_size (t : Tree (Padded I X)) (z : Bool) (d : Input X) :
    (t.onSlice z d).leaves ≤ t.leaves := by
  induction t
  · exact le_rfl
  rename_i i u v hu hv
  cases i
  · exact Nat.add_le_add hu hv
  simp only [onSlice, leaves]
  split <;> omega

theorem Tree.slice_run (t : Tree (Padded I X)) (z : Bool) (d : Input X) (x : Input I) :
    (t.onSlice z d).run x = (t.run (extendInput z d x) != z) := by
  induction t
  · rfl
  rename_i i u v hu hv
  rcases i with i | (_ | i)
  · cases h : x i <;> simp [onSlice, run, extendInput, h, hu, hv]
  · cases z <;> simp_all [onSlice, run, extendInput]
  cases h : d i <;> simp [onSlice, run, extendInput, h, hu, hv]

theorem Tree.padded_size (t : Tree I) (X : Type) (z : Bool) :
    (t.padded X z).leaves = t.leaves := by
  induction t <;> simp_all [padded, leaves]

theorem Tree.padded_run (t : Tree I) (z : Bool) (y : Input (Padded I X)) :
    (t.padded X z).run y = (t.run (fun i => y (.inl i)) != z) := by
  induction t
  · rfl
  rename_i i u v hu hv
  cases h : y (.inl i) <;> simp [padded, run, h, hu, hv]

theorem Builds.padded {f : Input I → Bool} {s : ℕ}
    (hf : Builds (fun x => f x = true) s) (X : Type) :
    Builds (fun x => balanced X f x = true) (2*s) := by
  obtain ⟨t, ht, he⟩ := hf
  refine ⟨.ask (.inr none) (t.padded X false) (t.padded X true), ?_, ?_⟩
  · simpa [Tree.leaves, Tree.padded_size, two_mul] using Nat.add_le_add ht ht
  intro y
  let x : Input I := fun i => y (.inl i)
  have heq : t.run x = f x := Bool.eq_iff_iff.mpr (he x)
  cases h : y (.inr none) <;> simp only [Tree.run, Tree.padded_run, balanced, h] <;>
    simp [show f (fun i => y (.inl i)) = t.run (fun i => y (.inl i)) from heq.symm]

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem by_slices (P : Input (Padded I X) → Bool) :
    (univ.filter fun y => P y = true).card =
    ∑ v : Bool × Input X, (univ.filter fun x => P (extendInput v.1 v.2 x) = true).card := by
  simp only [card_filter]
  rw [← Equiv.sum_comp (paddedEquiv I X), Fintype.sum_prod_type]
  rfl

theorem exact_balance (f : Input I → Bool) :
    2 * (univ.filter fun y => balanced X f y = true).card =
      Fintype.card (Input (Padded I X)) := by
  rw [by_slices, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Fintype.card_congr (paddedEquiv I X)]
  have each : ∀ d : Input X,
      (univ.filter fun x => balanced X f (extendInput true d x) = true).card +
        (univ.filter fun x => balanced X f (extendInput false d x) = true).card =
        Fintype.card (Input I) := by
    intro d
    simp only [card_filter, ← Finset.sum_add_distrib, balanced, extendInput]
    have hu : (∑ _ : Input I, (1:ℕ)) = Fintype.card (Input I) := by simp
    refine Eq.trans (sum_congr rfl ?_) hu
    intro x _
    exact (show ∀ b : Bool, (if (b != true) = true then 1 else 0) +
      (if (b != false) = true then 1 else 0) = (1:ℕ) by decide) (f x)
  simp [each, Fintype.card_prod, mul_assoc]

/-- Freeze the dummy variables and the balancing bit, and undo the
output flip separately on every slice. Averaging the resulting lower
bounds preserves the full error floor, without selecting a good slice. -/
theorem padded_lower {D W : ℕ} {f : Input I → Bool}
    (floor : ∀ t : Tree I, 4 * t.leaves ≤ 2^D →
      Fintype.card (Input I) ≤
        4 * (univ.filter fun x => (t.run x != f x) = true).card * 2^W)
    (t : Tree (Padded I X)) (small : 4 * t.leaves ≤ 2^D) :
    Fintype.card (Input (Padded I X)) ≤
      4 * (univ.filter fun y => (t.run y != balanced X f y) = true).card * 2^W := by
  let loss := fun y => (t.run y != balanced X f y)
  have mask : ∀ a b z : Bool, ((a != z) != b) = (a != (b != z)) := by decide
  have each : ∀ v : Bool × Input X, Fintype.card (Input I) ≤
      4 * (univ.filter fun x => loss (extendInput v.1 v.2 x) = true).card * 2^W := by
    intro v
    have h := floor (t.onSlice v.1 v.2)
      ((Nat.mul_le_mul_left 4 (t.slice_size v.1 v.2)).trans small)
    simpa only [Tree.slice_run, mask, loss, balanced, extendInput] using h
  have sum := sum_le_sum (s := univ) (fun v _ => each v)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, ← Finset.sum_mul,
    ← Finset.mul_sum, ← by_slices loss] at sum
  rw [← Fintype.card_congr (paddedEquiv I X), Fintype.card_prod]
  exact sum

end UniformBarrier
