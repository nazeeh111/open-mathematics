import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
## Packing light changes

Freeze the coordinates whose individual weight exceeds `1/(3d)`. The differences
of any two words agreeing there split into disjoint piles. Each pile has weight
at most `5/(6d)`, and selecting at most `d` piles stays strictly inside the ball
of weight one. The number of piles depends only on the degree and total weight.

We peel off one pile as soon as its weight first exceeds `1/(2d)`. The last
pile may be arbitrarily light and may consist entirely of zero-weight positions.
An empty set of changes needs no piles.
-/

open Finset
noncomputable section
namespace Direct.PolyPile

variable {I : Type*} [DecidableEq I] {w : I → ℝ} {S D : Finset I}
  {a b M : ℝ} {d : ℕ}

/-- A first crossing of the threshold `a` overshoots by at most one item. -/
private theorem crossing (ha : 0 ≤ a) (hw : ∀ i ∈ D, w i ≤ b)
    (big : a < ∑ i ∈ D, w i) :
    ∃ C ⊆ D, a < ∑ i ∈ C, w i ∧ ∑ i ∈ C, w i ≤ a + b := by
  induction D using Finset.induction_on with
  | empty =>
    rw [sum_empty] at big
    exact (not_lt_of_ge ha big).elim
  | @insert i D hi ih =>
    by_cases h : a < ∑ j ∈ D, w j
    · obtain ⟨C,sub,lo,up⟩ := ih (fun j hj => hw j (mem_insert_of_mem hj)) h
      exact ⟨C,sub.trans (subset_insert i D),lo,up⟩
    · refine ⟨insert i D,Subset.rfl,big,?_⟩
      rw [sum_insert hi,add_comm]
      exact add_le_add (le_of_not_gt h) (hw i (mem_insert_self i D))

/-- `a` units of weight pay for each pile except possibly the last one. -/
theorem pack (ha : 0 < a) (hb : 0 ≤ b) (hw : ∀ i ∈ D, 0 ≤ w i)
    (light : ∀ i ∈ D, w i ≤ b) :
    ∃ P : Finset (Finset I), P.biUnion id = D ∧
      (P : Set (Finset I)).PairwiseDisjoint id ∧
      (∀ C ∈ P, C.Nonempty ∧ ∑ i ∈ C, w i ≤ a + b) ∧
      (P.card : ℝ) * a ≤ a + ∑ i ∈ D, w i := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases big : a < ∑ i ∈ D, w i
    · obtain ⟨C,sub,lo,up⟩ := crossing ha.le light big
      have nonempty : C.Nonempty := by
        apply nonempty_iff_ne_empty.mpr
        intro e
        rw [e,sum_empty] at lo
        exact (not_lt_of_ge ha.le lo)
      have smaller := sdiff_ssubset sub nonempty
      obtain ⟨P,cover,disj,sizes,count⟩ := ih (D \ C) smaller
        (fun i hi => hw i (mem_sdiff.mp hi).1)
        (fun i hi => light i (mem_sdiff.mp hi).1)
      refine ⟨insert C P,?_,?_,?_,?_⟩
      · rw [biUnion_insert,cover,id_eq,union_sdiff_of_subset sub]
      · rw [coe_insert,Set.pairwiseDisjoint_insert]
        refine ⟨disj,?_⟩
        intro A hA _
        have hsub : A ⊆ D \ C := cover ▸ subset_biUnion_of_mem id (show A ∈ P from hA)
        exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hsub hj)).2 hi
      · intro A hA
        rcases mem_insert.mp hA with rfl | h
        · exact ⟨nonempty,up⟩
        · exact sizes A h
      · have n : ((insert C P).card : ℝ) ≤ P.card + (1 : ℝ) := by
          exact_mod_cast card_insert_le C P
        refine (mul_le_mul_of_nonneg_right n ha.le).trans ?_
        rw [← sum_sdiff (f := w) sub]
        linarith only [count,lo]
    · by_cases empty : D = ∅
      · subst D
        refine ⟨∅,by simp,by simp,by simp,?_⟩
        simpa using ha.le
      · refine ⟨{D},by simp,by simp,?_,?_⟩
        · intro C hC
          rw [mem_singleton.mp hC]
          exact ⟨nonempty_iff_ne_empty.mpr empty,
            (le_of_not_gt big).trans (le_add_of_nonneg_right hb)⟩
        · simpa using sum_nonneg hw

/-- The positions to freeze on a face with free coordinates `S`. -/
def heavy (S : Finset I) (w : I → ℝ) (d : ℕ) : Finset I :=
  S.filter fun i => 1 / (3 * d : ℝ) < w i

omit [DecidableEq I] in
theorem heavy_subset (S : Finset I) (w : I → ℝ) (d : ℕ) : heavy S w d ⊆ S :=
  filter_subset _ _

omit [DecidableEq I] in
theorem heavy_card (hd : 1 ≤ d) (hw : ∀ i ∈ S, 0 ≤ w i)
    (budget : ∑ i ∈ S, w i ≤ M) :
    ((heavy S w d).card : ℝ) ≤ 3 * d * M := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have pos : (0 : ℝ) < 3 * d := by linarith
  have cost : (∑ _i ∈ heavy S w d, 1 / (3 * d : ℝ)) ≤ M := by
    refine (sum_le_sum (s := heavy S w d) (g := w) ?_).trans ?_
    · exact fun _ hi => (mem_filter.mp hi).2.le
    · exact (sum_le_sum_of_subset_of_nonneg (heavy_subset S w d)
        fun i hi _ => hw i hi).trans budget
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at cost
  exact ((div_le_iff₀ pos).mp cost).trans_eq (mul_comm _ _)

/-- Every subset of the unfrozen positions can be partitioned into light piles.
The bound `1 + 2dM` allows one residual pile, including a pile of weight zero. -/
theorem light_piles (hd : 1 ≤ d) (hw : ∀ i ∈ S, 0 ≤ w i)
    (budget : ∑ i ∈ S, w i ≤ M) (sub : D ⊆ S \ heavy S w d) :
    ∃ P : Finset (Finset I), P.biUnion id = D ∧
      (P : Set (Finset I)).PairwiseDisjoint id ∧
      (∀ C ∈ P, C.Nonempty ∧ ∑ i ∈ C, w i ≤ 5 / (6 * d : ℝ)) ∧
      (P.card : ℝ) ≤ 1 + 2 * d * M ∧
      ∀ Q ⊆ P, Q.card ≤ d → ∑ i ∈ Q.biUnion id, w i < 1 := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have d2 : (0 : ℝ) < 2 * d := by linarith
  have d3 : (0 : ℝ) < 3 * d := by linarith
  have hD : D ⊆ S := fun _ hi => (mem_sdiff.mp (sub hi)).1
  have light : ∀ i ∈ D, w i ≤ 1 / (3 * d : ℝ) := by
    intro i hi
    apply le_of_not_gt
    intro h
    exact (mem_sdiff.mp (sub hi)).2 (mem_filter.mpr ⟨hD hi,h⟩)
  obtain ⟨P,cover,disj,sizes,count⟩ := pack (one_div_pos.mpr d2)
    (one_div_pos.mpr d3).le (fun i hi => hw i (hD hi)) light
  have cap : 1 / (2 * d : ℝ) + 1 / (3 * d : ℝ) = 5 / (6 * d : ℝ) := by
    field_simp
    ring
  rw [cap] at sizes
  refine ⟨P,cover,disj,sizes,?_,?_⟩
  · have bound := (sum_le_sum_of_subset_of_nonneg hD fun i hi _ => hw i hi).trans budget
    have paid := mul_le_mul_of_nonneg_right count d2.le
    rw [mul_assoc,div_mul_cancel₀ _ d2.ne',mul_one,add_mul,div_mul_cancel₀ _ d2.ne'] at paid
    exact paid.trans (add_le_add_left
      ((mul_le_mul_of_nonneg_right bound d2.le).trans_eq (mul_comm _ _)) _)
  · intro Q hQ small
    have sep : (Q : Set (Finset I)).PairwiseDisjoint id :=
      fun _ hi _ hj ne => disj (hQ hi) (hQ hj) ne
    rw [sum_biUnion sep]
    have qd : (Q.card : ℝ) ≤ d := by exact_mod_cast small
    have cap0 : (0 : ℝ) ≤ 5 / (6 * d : ℝ) := div_nonneg (by norm_num) (by linarith)
    calc
      _ ≤ ∑ _C ∈ Q, 5 / (6 * d : ℝ) := sum_le_sum fun C hC => (sizes C (hQ hC)).2
      _ = (Q.card : ℝ) * (5 / (6 * d : ℝ)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (d : ℝ) * (5 / (6 * d : ℝ)) := mul_le_mul_of_nonneg_right qd cap0
      _ = 5 / 6 := by field_simp; ring
      _ < 1 := by norm_num

/-- The complete packing estimate, including the count used in extrapolation. -/
theorem weighted_piles (hd : 1 ≤ d) (hM : 10 ≤ M) (hw : ∀ i ∈ S, 0 ≤ w i)
    (budget : ∑ i ∈ S, w i ≤ M) :
    ((heavy S w d).card : ℝ) ≤ 3 * d * M ∧
    ∀ D ⊆ S \ heavy S w d, ∃ P : Finset (Finset I),
      P.biUnion id = D ∧ (P : Set (Finset I)).PairwiseDisjoint id ∧
      (∀ C ∈ P, C.Nonempty ∧ ∑ i ∈ C, w i ≤ 5 / (6 * d : ℝ)) ∧
      (P.card : ℝ) ≤ 1 + 2 * d * M ∧ (P.card : ℝ) ≤ 21 / 10 * d * M ∧
      ∀ Q ⊆ P, Q.card ≤ d → ∑ i ∈ Q.biUnion id, w i < 1 := by
  refine ⟨heavy_card hd hw budget,?_⟩
  intro D hD
  obtain ⟨P,cover,disj,sizes,count,ball⟩ := light_piles hd hw budget hD
  refine ⟨P,cover,disj,sizes,count,count.trans ?_,ball⟩
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ M by linarith)
  linarith

end Direct.PolyPile
