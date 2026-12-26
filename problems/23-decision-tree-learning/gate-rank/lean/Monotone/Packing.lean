import Monotone.Joint
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! Fractional block sensitivity in homogeneous form. A list may repeat
a block, so the same definition applies to weighted certificates in a
multicover. All inequalities use exact rational arithmetic. -/
namespace CubeTree.Packing
open Finset

variable {I J : Type} [DecidableEq I]

def load (T : Finset J) (F : J → Finset I) (w : J → ℚ) (i : I) :=
  ∑ j ∈ T, if i ∈ F j then w j else 0

def Heavy (T : Finset J) (F : J → Finset I) (w : J → ℚ) (k : ℚ) : Prop :=
  ∃ i, (∑ j ∈ T, w j) ≤ k * load T F w i

def Cap (f : (I → Bool) → Bool) (x : I → Bool) (k : ℚ) : Prop :=
  ∀ {A : Type} (T : Finset A) (F : A → Finset I) (w : A → ℚ),
    (∀ j ∈ T, 0 ≤ w j) → 0 < (∑ j ∈ T, w j) →
    (∀ j ∈ T, f (Tree.encodeSet (F j) x) ≠ f x) → Heavy T F w k

def Forces (f : (I → Bool) → Bool) (b : Bool) (P : Finset I) : Prop :=
  ∀ x : I → Bool, (∀ i ∈ P, x i = b) → f x = b

theorem heavy (f : (I → Bool) → Bool) (x : I → Bool) (b : Bool) (k : ℚ)
    (hk : 0 ≤ k) (hc : Cap f x k) (hb : b ≠ f x)
    (T : Finset J) (F : J → Finset I) (w : J → ℚ)
    (hw : ∀ j ∈ T, 0 ≤ w j) (pos : 0 < (∑ j ∈ T, w j))
    (force : ∀ j ∈ T, Forces f b (F j)) :
    Heavy T F w k := by
  let S := fun j => (F j).filter (fun i => x i ≠ b)
  have sensitive (j : J) (hj : j ∈ T) : f (Tree.encodeSet (S j) x) ≠ f x := by
    refine ne_of_eq_of_ne (force j hj _ ?_) hb
    intro i hi
    cases e : x i <;> cases b <;> simp [Tree.encodeSet,S,hi,e]
  obtain ⟨i,hi⟩ := hc T S w hw pos sensitive
  refine ⟨i,hi.trans (mul_le_mul_of_nonneg_left ?_ hk)⟩
  unfold load
  apply sum_le_sum
  intro j hj
  by_cases h : i ∈ S j
  · have g := (mem_filter.mp h).1
    simp [h,g]
  rw [if_neg h]
  split
  · exact hw j hj
  · exact le_rfl

theorem either (f : (I → Bool) → Bool) (k : ℚ) (hk : 0 ≤ k)
    (best : ∃ x, Cap f x k) (T : Bool → Finset J)
    (F : Bool → J → Finset I) (w : Bool → J → ℚ)
    (hw : ∀ b, ∀ j ∈ T b, 0 ≤ w b j)
    (pos : ∀ b, 0 < (∑ j ∈ T b, w b j))
    (force : ∀ b, ∀ j ∈ T b, Forces f b (F b j)) :
    ∃ b, Heavy (T b) (F b) (w b) k := by
  obtain ⟨x,h⟩ := best
  refine ⟨!(f x),heavy f x _ k hk h ?_ _ _ _ (hw _) (pos _) (force _)⟩
  cases f x <;> decide

end CubeTree.Packing
