import Direct.PolyPileExtrapolate
import Direct.PolyFlipReturn

/-!
## From one weighted ball in every face to bounded slices

A face pins the coordinates in S to the original word x. On that face choose
the center y of a weighted ball. Its heavy free coordinates are the new block
B. The bound on the slice uses y on B and keeps x on S.
-/

open Finset
open Direct.PolyFlip (DegreeLE HasSlices)
namespace Direct.PolyPile

variable {I : Type} [Fintype I] {p : (I → Bool) → ℝ} {x : I → Bool}
  {d : ℕ} {M R : ℝ}

/-- Each face through x has a center y where all changes of weight less
than one keep the absolute value of p at most two. -/
def HasBalls (p : (I → Bool) → ℝ) (x : I → Bool) (M R : ℝ) : Prop :=
  ∀ S : Finset I, (S.card : ℝ) ≤ R → ∃ y : I → Bool, (∀ i ∈ S, y i = x i) ∧
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ M ∧
      ∀ z : I → Bool, (∀ i ∈ S, z i = x i) →
        (∑ i ∈ univ.filter (fun i => z i ≠ y i), w i) < 1 → |p z| ≤ 2

variable [DecidableEq I]

/-- One can pin at most 3dM additional coordinates to obtain a bounded slice.
The positions originally fixed to x remain fixed throughout the argument. -/
theorem hasSlices_tight (hd : 1 ≤ d) (hM : 10 ≤ M) (hp : DegreeLE d p)
    (balls : HasBalls p x M R) :
    HasSlices p x (3*d*M) (2*(12*M)^d) R := by
  intro S hS
  obtain ⟨y,hy,w,hw,budget,ball⟩ := balls S hS
  let F := univ \ S
  let B := heavy F w d
  have nonneg : ∀ i ∈ F, 0 ≤ w i := fun i _ => hw i
  have cost : ∑ i ∈ F, w i ≤ M :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun i _ _ => hw i).trans budget
  have apart : Disjoint B S := disjoint_left.mpr fun _ hi =>
    (mem_sdiff.mp (heavy_subset F w d hi)).2
  refine ⟨B,y,apart,heavy_card hd nonneg cost,?_⟩
  intro z hz pinned
  have localBound : ∀ D ⊆ F, (∑ i ∈ D, w i) < 1 →
      ∀ v : I → Bool, |p (fun i => if i ∈ D then v i else y i)| ≤ 2 := by
    intro D sub price v
    apply ball
    · intro i hi
      have off : i ∉ D := fun h => (mem_sdiff.mp (sub h)).2 hi
      rw [if_neg off,hy i hi]
    · refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hw i) price
      intro i hi
      have ne := (mem_filter.mp hi).2
      by_contra off
      exact ne (if_neg off)
  have bound := bounded_slice hd hM hp nonneg cost localBound (F \ B) Subset.rfl z
  have eq : (fun i => if i ∈ F \ B then z i else y i) = z := by
    funext i
    by_cases hi : i ∈ S
    · have off : i ∉ F \ B := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hi
      rw [if_neg off,hy i hi,hz i hi]
    by_cases hb : i ∈ B
    · have off : i ∉ F \ B := fun h => (mem_sdiff.mp h).2 hb
      rw [if_neg off,pinned i hb]
    exact if_pos (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hi⟩,hb⟩)
  rw [eq] at bound
  exact bound

/-- The rounded cost used by the normalized return estimate. -/
theorem hasSlices (hd : 1 ≤ d) (hM : 10 ≤ M) (hp : DegreeLE d p)
    (balls : HasBalls p x M R) :
    HasSlices p x (4*d*M) (2*(12*M)^d) R := by
  intro S hS
  obtain ⟨B,y,apart,cost,bound⟩ := hasSlices_tight hd hM hp balls S hS
  refine ⟨B,y,apart,cost.trans ?_,bound⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg d)) (by linarith)

end Direct.PolyPile
