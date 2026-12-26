import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
The angle obstruction used to certify repairs at a collection of
omitted triangles. Indices name sectors in cyclic order. A spoke i
has sectors i and i+1 on its sides. All angles may be normalized by π.
An open fan of angle less than two half-turns can be completed to a
circle using positive additional sectors in the exterior gap.
-/
namespace AngularCharges
open Finset
set_option maxHeartbeats 800000

def next (n i : ℕ) := if i + 1 < n then i + 1 else 0

def sides (n i : ℕ) : Finset ℕ := {i, next n i}

def Heavy (n : ℕ) (a : ℕ → ℝ) (i : ℕ) : Prop :=
  i < n ∧ 1 ≤ a i + a (next n i)

variable {n i j k : ℕ} {a : ℕ → ℝ}

theorem in_range (hi : i < n) : sides n i ⊆ range n := by
  intro x hx
  simp only [sides, next, mem_insert, mem_singleton] at hx
  apply mem_range.mpr
  split_ifs at hx <;> omega

theorem side_sum (hn : 5 ≤ n) (hi : i < n) :
    ∑ x ∈ sides n i, a x = a i + a (next n i) := by
  have ne : i ≠ next n i := by unfold next; split <;> omega
  simp [sides, ne]

theorem overlap (hn : 5 ≤ n) (pos : ∀ x < n, 0 < a x)
    (small : ∑ x ∈ range n, a x ≤ 2) (hi : Heavy n a i) (hj : Heavy n a j) :
    ¬Disjoint (sides n i) (sides n j) := by
  intro dis
  have card (x : ℕ) : (sides n x).card ≤ 2 := by
    exact le_trans (card_insert_le _ _) (by simp)
  have bound : (sides n i ∪ sides n j).card < (range n).card := by
    rw [card_range]
    have aux := card_union_le (sides n i) (sides n j)
    have l := card i
    have r := card j
    omega
  have strict := Finset.ssubset_iff_subset_ne.mpr
    ⟨union_subset (in_range hi.1) (in_range hj.1), ne_of_apply_ne Finset.card bound.ne⟩
  obtain ⟨w, hw, absent⟩ := Finset.exists_of_ssubset strict
  have lt := sum_lt_sum_of_subset (f := a) strict.1 hw absent (pos w (mem_range.mp hw))
    (fun x hx _ => (pos x (mem_range.mp hx)).le)
  rw [sum_union dis, side_sum hn hi.1, side_sum hn hj.1] at lt
  linarith [hi.2, hj.2]

theorem consecutive (hn : 5 ≤ n) (pos : ∀ x < n, 0 < a x)
    (small : ∑ x ∈ range n, a x ≤ 2) (hi : Heavy n a i) (hj : Heavy n a j)
    (ne : i ≠ j) : i = next n j ∨ j = next n i := by
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp (overlap hn pos small hi hj)
  simp only [sides, mem_insert, mem_singleton] at hx hy
  have u := hi.1
  have v := hj.1
  unfold next at *
  split_ifs at * <;> omega

theorem two_only (hn : 5 ≤ n) (pos : ∀ x < n, 0 < a x)
    (small : ∑ x ∈ range n, a x ≤ 2) (hi : Heavy n a i) (hj : Heavy n a j)
    (hk : Heavy n a k) (ne : i ≠ j) : k = i ∨ k = j := by
  by_contra h
  have ij := consecutive hn pos small hi hj ne
  have ik := consecutive hn pos small hi hk (fun e => h (.inl e.symm))
  have jk := consecutive hn pos small hj hk (fun e => h (.inr e.symm))
  have u := hi.1
  have v := hj.1
  have w := hk.1
  unfold next at ij ik jk
  split_ifs at ij ik jk <;> omega

theorem cap (hn : 5 ≤ n) (pos : ∀ x < n, 0 < a x)
    (small : ∑ x ∈ range n, a x ≤ 2) (paid : Finset ℕ)
    (big : ∀ i ∈ paid, Heavy n a i) : paid.card ≤ 2 := by
  by_cases h : paid.card ≤ 1
  · omega
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp (by omega : 1 < paid.card)
  have s : paid ⊆ {i, j} := by
    intro k hk
    simpa only [mem_insert, mem_singleton] using
      two_only hn pos small (big i hi) (big j hj) (big k hk) ne
  exact le_trans (card_le_card s) (by simp [ne])

#print axioms in_range
#print axioms side_sum
#print axioms overlap
#print axioms consecutive
#print axioms two_only
#print axioms cap
end AngularCharges
