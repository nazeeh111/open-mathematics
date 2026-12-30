import Direct.SweepCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Integer conservation of weight on a finite set of states. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

open scoped BigOperators

/-- Arrivals include an initial credit. Every retained state either finishes
or sends at least its own credit forward among these states. -/
theorem flow {J : Type} (T : Finset J) (initial incoming : J → ℕ)
    (send : J → J → ℕ) (cut unit : ℕ) (done : J → Prop)
    (start : T.card * cut < unit * ∑ x ∈ T, initial x)
    (arrive : ∀ y ∈ T, initial y + ∑ x ∈ T, send x y ≤ incoming y)
    (carry : ∀ x ∈ T, cut ≤ unit * incoming x → ¬ done x →
      incoming x ≤ ∑ y ∈ T, send x y) :
    ∃ x ∈ T, cut ≤ unit * incoming x ∧ done x := by
  by_contra no
  have debit (x) (a : x ∈ T) :
      unit * incoming x ≤ cut + unit * ∑ y ∈ T, send x y := by
    by_cases h : cut ≤ unit * incoming x
    · exact (Nat.mul_le_mul_left _ (carry x a h fun z => no ⟨x,a,h,z⟩)).trans
        (Nat.le_add_left _ _)
    exact (Nat.lt_of_not_ge h).le.trans (Nat.le_add_right _ _)
  have below := Finset.sum_le_sum debit
  have above := Finset.sum_le_sum arrive
  rw [sum_add_distrib,sum_comm] at above
  have nsmul (n b : ℕ) : n • b = n * b := by
    induction n with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ih, Nat.succ_mul]
  rw [sum_add_distrib, sum_const, nsmul, ← mul_sum, ← mul_sum] at below
  have paid := Nat.mul_le_mul_left unit above
  rw [Nat.mul_add] at paid
  omega

theorem flow_on_subsets (C : Finset I) (k credit : ℕ) (budget : C.card ≤ k)
    (pos : 0 < credit) (incoming : Finset I → ℕ)
    (send : Finset I → Finset I → ℕ) (done : Finset I → Prop)
    (arrive : ∀ Y ⊆ C, (if Y = ∅ then credit else 0) +
      ∑ X ∈ C.powerset, send X Y ≤ incoming Y)
    (carry : ∀ X ⊆ C, credit ≤ 2^(k+1) * incoming X → ¬done X →
      incoming X ≤ ∑ Y ∈ C.powerset, send X Y) :
    ∃ X ⊆ C, credit ≤ 2^(k+1) * incoming X ∧ done X := by
  have cost : C.powerset.card * credit < 2^(k+1) *
      ∑ Y ∈ C.powerset, (if Y = ∅ then credit else 0) := by
    rw [card_powerset, sum_ite_eq']
    simp only [mem_powerset, empty_subset, if_true]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_of_le budget)) pos
  obtain ⟨X,a,h⟩ := flow C.powerset (fun Y => if Y = ∅ then credit else 0)
    incoming send credit (2^(k+1)) done cost
    (fun Y y => arrive _ (mem_powerset.mp y)) (fun X x => carry _ (mem_powerset.mp x))
  exact ⟨X,mem_powerset.mp a,h⟩

end Direct.Sweep
