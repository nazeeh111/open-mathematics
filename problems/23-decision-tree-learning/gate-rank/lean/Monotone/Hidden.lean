import Monotone.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! A cut in an ordinary tree and an ignored bit in a fresh evaluation.
The numerical estimates use rational weights for the finite probability space. -/
namespace CubeTree.Hidden
open Finset Tree
variable {X J : Type} [DecidableEq J] [Fintype J]

def answer (rest : X → Bool) (armed : X → Finset J) (x : X) (b : J → Bool) : Bool :=
  rest x || decide (∃ j ∈ armed x, b j = true)

def misses (h rest : X → Bool) (armed : X → Finset J) (x : X) : ℕ :=
  ∑ b : J → Bool, if answer rest armed x b = h x then 0 else 1

theorem pair (h rest : X → Bool) (armed : X → Finset J) (x : X)
    (off : rest x = false) (j : J) (one : armed x = {j}) :
    2 * misses h rest armed x = Fintype.card (J → Bool) := by
  let cost := fun b : J → Bool => if answer rest armed x b = h x then 0 else (1 : ℕ)
  change 2 * (∑ b, cost b) = _
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← Equiv.sum_comp (turn j) cost]
  rw [←sum_add_distrib]
  calc
    _ = ∑ _ : J → Bool, 1 := by
      apply sum_congr rfl
      intro b _
      cases u : h x <;> cases v : b j <;> simp [cost, answer, one, off, turn, toggle, u, v]
    _ = _ := by simp

theorem fresh_bit (h rest : X → Bool) (armed : X → Finset J) (pool event : Finset X)
    (inside : event ⊆ pool) (ok : ∀ x ∈ event, rest x = false ∧ ∃ j, armed x = {j}) :
    event.card * Fintype.card (J → Bool) ≤ 2 * ∑ x ∈ pool, misses h rest armed x := by
  rw [mul_sum]
  calc
    _ = ∑ _ ∈ event, Fintype.card (J → Bool) := by simp
    _ = ∑ x ∈ event, 2 * misses h rest armed x := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨a,j,b⟩ := ok x hx
      exact (pair h rest armed x a j b).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => Nat.zero_le _)

/-- The four pairs (h,f) in order 00, 01, 10, 11 conditional on a transcript. -/
theorem advantage (u v w z a : ℚ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (minor : u+w ≤ v+z) (win : a ≤ u-v) :
    a ≤ u+v ∧ a ≤ w+z ∧ a ≤ u+w ∧ a ≤ v+z := by
  constructor
  · linarith
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem cut (S : Finset X) (mass gain : X → ℚ) (a : ℚ)
    (nn : ∀ x ∈ S, 0 ≤ mass x) (total : ∑ x ∈ S, mass x = 1)
    (ub : ∀ x ∈ S, gain x ≤ 1) (ha : 0 ≤ a)
    (score : 3*a/4 ≤ ∑ x ∈ S, mass x * gain x) :
    a/4 ≤ ∑ x ∈ S with a/2 ≤ gain x, mass x := by
  rw [sum_filter]
  have up : (∑ x ∈ S, mass x * gain x) ≤
      ∑ x ∈ S, (mass x * (a/2) + if a/2 ≤ gain x then mass x else 0) := by
    apply sum_le_sum
    intro x h
    split
    · exact le_trans (show mass x * gain x ≤ mass x from
        (mul_le_mul_of_nonneg_left (ub x h) (nn x h)).trans (mul_one _).le)
        (le_add_of_nonneg_left (mul_nonneg (nn x h) (by linarith)))
    · rename_i lt
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge lt) (nn x h)
  rw [sum_add_distrib,←sum_mul,total,one_mul] at up
  linarith

end CubeTree.Hidden
