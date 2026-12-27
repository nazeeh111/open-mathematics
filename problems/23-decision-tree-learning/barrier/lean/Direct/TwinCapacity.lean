import Direct.TwinContinue
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Weights of calls and their available path capacities. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot
variable {I : Type} [DecidableEq I] {C K x y : I → Bool}
  {t : Test I} {w : I → ℝ} {V : ℝ} {A B : Finset I}

/-- The inequalities are explicit inputs to local comparison lemmas. -/
structure Capacity (t : Test I) (C : I → Bool) (w : I → ℝ) (V : ℝ) : Prop where
  positive : ∀ i, 0 ≤ w i
  hard : ∀ z, (∑ i ∈ t.seen z, w i) ≤ V
  pay : ∀ z, (t.toll C z : ℝ) + (∑ i ∈ t.seen z, w i) ≤ V+1
  live : ∀ (k a z : I → Bool), t.query k a ≠ none →
    (∀ i ∈ t.front k a, a i = z i) →
    (t.paid C k a : ℝ) + (∑ i ∈ t.seen z, w i) ≤ V

omit [DecidableEq I] in
theorem contained (nonneg : ∀ i, 0 ≤ w i) (h : A ⊆ B) :
    (∑ i ∈ A, w i) ≤ ∑ i ∈ B, w i :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => nonneg i

theorem add_paid {S : Finset I} (pos : ∀ i, 0 ≤ w i)
    (m : Disjoint A B) (a : A ⊆ S) (b : B ⊆ S) :
    (∑ i ∈ A, w i) + (∑ i ∈ B, w i) ≤ ∑ i ∈ S, w i := by
  rw [← sum_union m]
  exact contained pos (union_subset a b)

theorem add_one {S : Finset I} {j : I} (pos : ∀ i, 0 ≤ w i)
    (m : j ∉ A) (a : A ⊆ S) (b : j ∈ S) :
    w j + (∑ i ∈ A, w i) ≤ ∑ i ∈ S, w i := by
  rw [← sum_insert m]
  exact contained pos (insert_subset b a)

theorem no_pair {i j : I} (ref : Capacity t C w V)
    (a : i ∈ t.seen x) (b : j ∈ t.seen x) (d : i ≠ j) :
    w i + w j ≤ V := by
  have u := add_one (A := {j}) ref.positive (by simpa using d)
    (singleton_subset_iff.mpr b) a
  rw [sum_singleton] at u
  exact u.trans (ref.hard x)

end Direct.Twin
