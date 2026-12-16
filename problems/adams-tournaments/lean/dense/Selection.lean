import MarkedTest
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
Choosing a target with two common out-neighbors, and the
optimization over optional labels used in the marked census.
-/
open OMA.S_opg_adams_conjecture
namespace Adam.Marked
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (T : V n → V n → Prop) (x : V n)

/-- Double-count the arcs induced on an arbitrary vertex set. -/
theorem out_sum (hirr : ∀ i, ¬ T i i)
    (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i)) (S : Finset (V n)) :
    2 * (∑ i ∈ S, (S ∩ outs T i).card) = S.card * (S.card-1) := by
  let f := fun i j => if T i j then (1 : ℕ) else 0
  have row (i : V n) : (S ∩ outs T i).card = ∑ j ∈ S, f i j := by
    have eq : S ∩ outs T i = S.filter (T i) := by
      ext j
      simp [outs]
    rw [eq]
    simp [f]
  have same (i j : V n) : f i j + f j i = if j ≠ i then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simp [f, hirr]
    · by_cases a : T j i <;> simp [f, ht i j h, Ne.symm h, a]
  have diag (i : V n) (hi : i ∈ S) :
      (∑ j ∈ S, (f i j + f j i)) = S.card - 1 := by
    have eq : S.filter (fun j => j ≠ i) = S.erase i := by
      ext j
      simp [and_comm]
    simp_rw [same]
    rw [← sum_filter, eq, sum_const, card_erase_of_mem hi]
    simp
  calc
    _ = (∑ i ∈ S, ∑ j ∈ S, f i j) + ∑ j ∈ S, ∑ i ∈ S, f i j := by
      rw [two_mul]
      simp_rw [row]
      congr 1
      exact sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i) := by simp_rw [sum_add_distrib]
    _ = ∑ _i ∈ S, (S.card - 1) := sum_congr rfl diag
    _ = _ := by simp

/-- Among the eligible heads one may maximize outdegree, ties allowed. -/
theorem choose_head (hirr : ∀ i, ¬ T i i)
    (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i)) (hd : 4 ≤ (outs T x).card) :
    ∃ y, T x y ∧ 2 ≤ (outs T x ∩ outs T y).card ∧
      ∀ z, T x z → 2 ≤ (outs T x ∩ outs T z).card →
        (outs T z).card ≤ (outs T y).card := by
  let S := outs T x
  let U := S.filter fun i => 2 ≤ (S ∩ outs T i).card
  have hn : U.Nonempty := by
    by_contra empty
    have small (i : V n) (hi : i ∈ S) : (S ∩ outs T i).card ≤ 1 := by
      by_contra! large
      exact empty ⟨i, mem_filter.mpr ⟨hi, large⟩⟩
    have le := sum_le_sum small
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at le
    have bound := out_sum T hirr ht S
    have h : 4 ≤ S.card := hd
    have g : 3 ≤ S.card - 1 := by omega
    have prod := Nat.mul_le_mul_left S.card g
    omega
  obtain ⟨y, hy, maximum⟩ := exists_max_image U (fun v => (outs T v).card) hn
  have m := mem_filter.mp hy
  refine ⟨y, (mem_filter.mp m.1).2, m.2, ?_⟩
  intro z e r
  exact maximum z (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, e⟩, r⟩)

/-- Exchange inequality. The chosen labels have at least as much weight
as the alternatives of the same size when every chosen difference is
at least every dropped difference. Only the two set differences matter. -/
theorem heavier {α : Type*} [DecidableEq α] (w : α → ℤ) (S B : Finset α)
    (hs : S.card = B.card)
    (order : ∀ i ∈ B \ S, ∀ j ∈ S \ B, w i ≤ w j) :
    ∑ i ∈ B, w i ≤ ∑ i ∈ S, w i := by
  have eq : (B \ S).card = (S \ B).card := by
    have a := card_sdiff_add_card_inter S B
    have b := card_sdiff_add_card_inter B S
    rw [inter_comm] at a
    omega
  have le : ∑ i ∈ B \ S, w i ≤ ∑ j ∈ S \ B, w j := by
    by_cases h : (B \ S).Nonempty
    · obtain ⟨z,hz,best⟩ := exists_max_image _ w h
      calc
        _ ≤ ∑ _i ∈ B \ S, w z := sum_le_sum best
        _ = ∑ _j ∈ S \ B, w z := by rw [sum_const, sum_const, eq]
        _ ≤ _ := sum_le_sum (order z hz)
    · have t := not_nonempty_iff_eq_empty.mp h
      have b : S \ B = ∅ := card_eq_zero.mp (by rw [← eq,t,card_empty])
      simp [t,b]
  have a := sum_inter_add_sum_sdiff B S w
  have b := sum_inter_add_sum_sdiff S B w
  rw [inter_comm] at a
  omega

end
end Adam.Marked
