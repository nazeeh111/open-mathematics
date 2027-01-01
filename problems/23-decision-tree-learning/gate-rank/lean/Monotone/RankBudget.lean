import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact monotone stopping tests and the size of the search for batches.
The estimates only determine the order in which subsets are offered. -/
namespace CubeTree.RankBudget
open Finset
variable {I : Type}
section
variable [DecidableEq I]

/-- A monotone function is a disjunction on S if all its singletons
are positive there and the largest input avoiding S is negative. -/
theorem disjunction (f : Finset I → Prop) (U S X : Finset I)
    (inc : ∀ a b, a ⊆ b → f a → f b)
    (live : ∀ i ∈ S, f {i}) (test : ¬ f (U \ S)) (hx : X ⊆ U) :
    f X ↔ ∃ i ∈ S, i ∈ X := by
  constructor
  · intro yes
    by_contra h
    apply test
    refine inc X _ ?_ yes
    intro i hi
    exact mem_sdiff.mpr ⟨hx hi,fun p => h ⟨i,p,hi⟩⟩
  · rintro ⟨i,si,xi⟩
    exact inc _ _ (singleton_subset_iff.mpr xi) (live i si)

theorem conjunction (f : Finset I → Prop) (U S X : Finset I)
    (inc : ∀ a b, a ⊆ b → f a → f b)
    (dead : ∀ i ∈ S, ¬ f (U.erase i)) (test : f S) (hx : X ⊆ U) :
    f X ↔ S ⊆ X := by
  constructor
  · intro yes i hi
    by_contra h
    apply dead i hi
    refine inc X _ ?_ yes
    intro j hj
    exact mem_erase.mpr ⟨fun eq => h (eq ▸ hj), hx hj⟩
  · intro hs
    exact inc S X hs test

end

/-- A margin is needed only between the intended batch and outsiders.
The bits within the pool may be tied. -/
theorem gap {a b x y d : ℚ} (pos : 0 < d)
    (apart : b+d ≤ a) (left : a ≤ x+d/3) (right : y ≤ b+d/3) :
    y < x := by linarith

theorem offers (F : Finset (Finset I)) (P : Finset I) (j c : ℕ)
    (inside : ∀ S ∈ F, S ⊆ P) (width : ∀ S ∈ F, S.card = j)
    (price : P.card.choose j * 2^j ≤ 2^c) :
    F.card * 2^j ≤ 2^c := by
  have sub : F ⊆ powersetCard j P := by
    intro S hS
    exact mem_powersetCard.mpr ⟨inside S hS, width S hS⟩
  have h := card_le_card sub
  rw [card_powersetCard] at h
  exact le_trans (Nat.mul_le_mul_right _ h) price

/-- When each batch is written out, each of its answers gets a fresh
continuation, even if two residual targets agree. -/
theorem copies (A : Finset I) (cost : I → ℕ) (k j b : ℕ)
    (arity : A.card = 2^j) (room : j ≤ b)
    (ok : ∀ i ∈ A, cost i ≤ k*2^(b-j)) :
    (∑ i ∈ A, cost i) ≤ k*2^b := by
  calc
    _ ≤ ∑ _ ∈ A, k * 2^(b-j) := sum_le_sum ok
    _ = k*2^b := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, arity, mul_left_comm, ← pow_add,
        Nat.add_sub_of_le room]

def slots (b : ℕ) : ℕ :=
  ∑ i ∈ range b, (i+1)*2^(i+1)*8^(b-(i+1))

theorem advance (b : ℕ) :
    slots (b+1) = 8*slots b + (b+1)*2^(b+1) := by
  unfold slots
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [show b+1-(i+1) = b-(i+1)+1 by omega, pow_succ]
  ring

theorem finiteSum (b : ℕ) :
    9*slots b + (3*b+4)*2^b = 4*8^b := by
  induction b with
  | zero => simp [slots]
  | succ b ih =>
    rw [advance, pow_succ, pow_succ]
    linarith

/-- The sum is over prices, starting at one. The recurrence counts
the root, failed searches and all replies of successful searches. -/
theorem calls (T : ℕ → ℕ) (start : T 0 ≤ 1)
    (step : ∀ b, 0 < b → T b ≤ 1 +
      ∑ i ∈ range b, (i+1)*2^(i+1)*T (b-(i+1))) (b : ℕ) :
    T b ≤ 8^b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hz : b = 0
    · subst b
      simpa using start
    have hp : 0 < b := by omega
    have e : 2 ≤ 8^b := by
      cases b with
      | zero => exact False.elim (by omega)
      | succ k =>
        rw [pow_succ]
        have hk : 0 < 8^k := Nat.pow_pos (by decide)
        omega
    refine le_trans (step b hp) (le_trans (Nat.add_le_add_left ?_ 1)
      (show 1 + slots b ≤ 8^b by have hh := finiteSum b; omega))
    unfold slots
    apply sum_le_sum
    intro i hi
    exact Nat.mul_le_mul_left _ (ih _ (by omega))

end CubeTree.RankBudget
