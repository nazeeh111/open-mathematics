import Direct.PolyFlipInterpolate
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Iterating a bounded-slice lemma while preserving the initial word. -/

open Finset
namespace Direct.PolyFlip

variable {I : Type} {d : ℕ} {p : (I → Bool) → ℝ} {C A R : ℝ}

/-- In any face pinning at most R positions in `S` to `x`, at most `C` additional free coordinates
can be set to values from some `y` to obtain the bound `A`. -/
def HasSlices (p : (I → Bool) → ℝ) (x : I → Bool) (C A R : ℝ) : Prop :=
  ∀ S : Finset I, (S.card : ℝ) ≤ R → ∃ (B : Finset I) (y : I → Bool),
    Disjoint B S ∧ (B.card : ℝ) ≤ C ∧
    ∀ w : I → Bool, (∀ k ∈ S, w k = x k) → (∀ k ∈ B, w k = y k) → |p w| ≤ A

/-- Choose successive blocks. The recursion remembers only the set of
pinned coordinates. The next face uses the original values on this set,
so a saved setting need never be compatible with a later one. -/
theorem adaptive_blocks (x : I → Bool) (slice : HasSlices p x C A R) (n : ℕ)
    (cost : (n : ℝ) * C ≤ R) (hC : 0 ≤ C) :
    ∃ (B : Fin n → Finset I) (y : Fin n → I → Bool),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, ((B i).card : ℝ) ≤ C) ∧
      ∀ i (w : I → Bool), (∀ j, j < i → ∀ k ∈ B j, w k = x k) →
        (∀ k ∈ B i, w k = y i k) → |p w| ≤ A := by
  classical
  have trial (S : Finset I) : ∃ (B : Finset I) (y : I → Bool),
      Disjoint B S ∧ (B.card : ℝ) ≤ C ∧ ((S.card : ℝ) ≤ R →
      ∀ w : I → Bool, (∀ k ∈ S, w k = x k) → (∀ k ∈ B, w k = y k) → |p w| ≤ A) := by
    by_cases h : (S.card : ℝ) ≤ R
    · obtain ⟨B, y, e, g, bnd⟩ := slice S h
      exact ⟨B, y, e, g, fun _ => bnd⟩
    · exact ⟨∅, x, by simp, by simpa using hC, fun bad => (h bad).elim⟩
  let b (S : Finset I) := (trial S).choose
  let v (S : Finset I) := (trial S).choose_spec.choose
  have step (S) : Disjoint (b S) S ∧ ((b S).card : ℝ) ≤ C ∧
      ((S.card : ℝ) ≤ R → ∀ w : I → Bool, (∀ k ∈ S, w k = x k) → (∀ k ∈ b S, w k = v S k) →
        |p w| ≤ A) := (trial S).choose_spec.choose_spec
  let F := Nat.rec (motive := fun _ => Finset I) ∅ (fun _ S => S ∪ b S)
  have next (i : ℕ) : F (i + 1) = F i ∪ b (F i) := rfl
  have count (i : ℕ) : ((F i).card : ℝ) ≤ i * C := by
    induction i with
    | zero =>
      have : F 0 = ∅ := rfl
      simp [this]
    | succ i ih =>
      rw [next, Nat.cast_succ, add_mul, one_mul]
      exact (Nat.cast_le.mpr (card_union_le _ _)).trans
        (by rw [Nat.cast_add]; exact add_le_add ih (step _).2.1)
  have mono : Monotone F := monotone_nat_of_le_succ fun i => by
    rw [next]
    exact subset_union_left
  have apart {i j : ℕ} (h : i < j) : Disjoint (b (F j)) (b (F i)) := by
    have sub : b (F i) ⊆ F (i + 1) := by rw [next]; exact subset_union_right
    exact disjoint_of_subset_right (sub.trans (mono h)) (step _).1
  have covered (i : ℕ) : ∀ k ∈ F i, ∃ j < i, k ∈ b (F j) := by
    induction i with
    | zero => exact fun k hk => (not_mem_empty k hk).elim
    | succ i ih =>
      intro k hk
      rw [next] at hk
      rcases mem_union.mp hk with h | h
      · obtain ⟨j, hj, e⟩ := ih k h
        exact ⟨j, Nat.lt_succ_of_lt hj, e⟩
      · exact ⟨i, Nat.lt_succ_self i, h⟩
  refine ⟨fun i => b (F i.val), fun i => v (F i.val), ?_, fun i => (step _).2.1, ?_⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact (apart (show i.val < j.val from h)).symm
    · exact apart (show j.val < i.val from h)
  · intro i w prev now
    have small := (count i.val).trans ((mul_le_mul_of_nonneg_right
      (show (i.val : ℝ) ≤ n from Nat.cast_le.mpr i.isLt.le) hC).trans cost)
    apply (step (F i.val)).2.2 small w _ now
    intro k hk
    obtain ⟨j, hj, e⟩ := covered i.val k hk
    exact prev ⟨j, hj.trans i.isLt⟩ hj k e

variable [DecidableEq I]

/-- After `d+1` steps, pinning the union to the original word suffices.
Both the size of the union and the loss from interpolation are explicit. -/
theorem return_bound (hp : DegreeLE d p) (x : I → Bool) (slice : HasSlices p x C A R)
    (budget : ((d+1 : ℕ) : ℝ) * C ≤ R) (hC : 0 ≤ C) :
    ∃ S : Finset I, (S.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * C ∧
      ∀ z : I → Bool, (∀ k ∈ S, z k = x k) → |p z| ≤ ((2 : ℝ) ^ (d + 1) - 1) * A := by
  obtain ⟨B, y, hd, size, bounds⟩ := adaptive_blocks x slice (d + 1) budget hC
  refine ⟨univ.biUnion B, ?_, ?_⟩
  · calc
      _ ≤ ((∑ i, (B i).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ = ∑ i, ((B i).card : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ _i : Fin (d + 1), C := sum_le_sum (fun i _ => size i)
      _ = _ := by rw [sum_const, nsmul_eq_mul, Finset.card_fin]
  · intro z hz
    exact interpolate hp B hd x y bounds z fun i k hk =>
      hz k (mem_biUnion.mpr ⟨i, mem_univ _, hk⟩)

/-- With the slice estimate for normalized tests, the extra pins cost
at most `4 d (d+1) M` and the resulting uniform bound is `4 (24 M)^d`. -/
theorem normalized_return (hp : DegreeLE d p) (x : I → Bool) {M : ℝ}
    (hM : 0 ≤ M)
    (slice : HasSlices p x (4 * d * M) (2 * (12 * M) ^ d) (4 * d * (d + 1) * M)) :
    ∃ S : Finset I, (S.card : ℝ) ≤ 4 * d * (d + 1) * M ∧
      ∀ z : I → Bool, (∀ k ∈ S, z k = x k) → |p z| ≤ 4 * (24 * M) ^ d := by
  have positive : 0 ≤ 4 * (d : ℝ) * M :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hM
  obtain ⟨S, cost, bound⟩ := return_bound hp x slice
    (by rw [Nat.cast_succ]; exact le_of_eq (by ring)) positive
  refine ⟨S, cost.trans_eq ?_, fun z hz => (bound z hz).trans ?_⟩
  · rw [Nat.cast_succ, ← mul_assoc, mul_comm ((d : ℝ) + 1) (4 * d)]
  · have nonneg : 0 ≤ 2 * (12 * M) ^ d := mul_nonneg (by norm_num)
      (pow_nonneg (mul_nonneg (by norm_num) hM) _)
    apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) nonneg)
    rw [pow_succ, mul_comm ((2 : ℝ) ^ d) 2, mul_mul_mul_comm, ← mul_pow, ← mul_assoc (2 : ℝ) 12]
    norm_num

end Direct.PolyFlip
