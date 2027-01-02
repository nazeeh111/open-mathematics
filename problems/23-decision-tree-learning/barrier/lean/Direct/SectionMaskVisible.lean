import Direct.SectionGrowthVisibility
import Direct.SectionMaskCount
import Direct.SectionMaskRows

/-!
# The ideal mask test on actual internal words

An internal mask `D` overwrites just the positions in `D` with an independent
word. Exterior coordinates can be split arbitrarily into shared and fresh bits.
The comparison is possible exactly when it is possible on the internal mask
intersected with the target positions. An empty intersection gives zero hits.
The conclusion holds for both the full-block and the bounded-row test.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

open Growth (Word Block Projection readBits writeBits height target)

variable {H I S U : Type} {r : ℕ}

/-- The second draw retains the first draw outside the mask. -/
def overwrite (D : Finset H) (h h' : Word H) : Word H :=
  writeBits D (readBits D h') h

@[simp] theorem overwrite_empty : overwrite (∅ : Finset H) = fun h _ => h := by
  funext h h' i
  simp [overwrite, writeBits]

/-- At a fixed remaining word, the block index varies all bits of `C`. -/
def blocks (L : Word H → Block I r) (C : Finset H) (h : Word H) (c : Word C) :
    Block I r :=
  L (writeBits C c h)

variable [Fintype H]

/-- The no-growth assumption in the stage analysis is exactly the required
pointwise rank cap on these stacks. -/
theorem blocks_cap {L : Word H → Block I r} {C : Finset H}
    (noGrowth : height (Growth.stack L C) ≤ height L) (h : Word H) :
    rowRank (stack (blocks L C h)) ≤ height L :=
  (Growth.rank_le_height (Growth.stack L C) h).trans noGrowth

theorem gate_height (L : Word H → Block I r) (h : Word H) :
    gate (height L) (L h) = if height L = r then L h else Growth.trim L h := by
  have iff : height L ≤ rowRank (L h) ↔ Growth.rowRank (L h) = height L :=
    ⟨fun a => le_antisymm (Growth.rank_le_height L h) a, fun e => e.ge⟩
  by_cases full : height L = r
  · simp [gate, full]
  · simp only [gate, Fintype.card_fin, full, false_or, iff, if_false, Growth.trim]

theorem gate_of_agree {L : Word H → Block I r} {x y : Word H}
    (agree : ∀ i ∈ target L, x i = y i) :
    gate (height L) (L x) = gate (height L) (L y) := by
  rw [gate_height, gate_height]
  by_cases full : height L = r
  · rw [if_pos full, if_pos full]
    simp only [Growth.target, if_pos full] at agree
    exact Growth.agree_relevant L x y agree
  · rw [if_neg full, if_neg full]
    simp only [Growth.target, if_neg full] at agree
    exact Growth.agree_relevant (Growth.trim L) x y agree

/-- Varying the unobserved positions and the positions already written into
the row index does not change the filtered coefficients. -/
theorem filtered_blocks_of_agree {L : Word H → Block I r} {C : Finset H} {x y : Word H}
    (agree : ∀ i ∈ target L, i ∉ C → x i = y i) :
    filtered (height L) (blocks L C x) = filtered (height L) (blocks L C y) := by
  apply Matrix.ext
  rintro ⟨c, d⟩ j
  have he : gate (height L) (L (writeBits C c x)) = gate (height L) (L (writeBits C c y)) := by
    apply gate_of_agree
    intro i hi
    by_cases hc : i ∈ C
    · simp [writeBits, hc]
    · simp [writeBits, hc, agree i hi hc]
  exact congrArg (fun A => A d j) he

private theorem filtered_inter (L : Word H → Block I r) (C D : Finset H) (h h' : Word H) :
    filtered (height L) (blocks L C (overwrite D h h')) =
      filtered (height L) (blocks L C (overwrite (D ∩ target L) h h')) := by
  apply filtered_blocks_of_agree
  intro i hi _
  by_cases hd : i ∈ D <;> simp [overwrite, writeBits, readBits, hd, hi]

theorem positive_inter (L : Word H → Block I r) (C D : Finset H) :
    Positive (height L) (blocks L C) (overwrite D) ↔
      Positive (height L) (blocks L C) (overwrite (D ∩ target L)) :=
  positive_iff_of_filtered_eq (filtered_inter L C D)

/-- Short-block version with a threshold applied to each ordered row tuple. -/
def shortBlocks (L : Word H → Block I r) (C : Finset H) (h : Word H) :=
  tuples (height L) (blocks L C h)

theorem short_cap {L : Word H → Block I r} {C : Finset H}
    (noGrowth : height (Growth.stack L C) ≤ height L) (h : Word H) :
    rowRank (stack (shortBlocks L C h)) ≤ height L :=
  (rowRank_tuples_le _ _).trans (blocks_cap noGrowth h)

theorem short_positive_inter (L : Word H → Block I r) (C D : Finset H) :
    Positive (height L) (shortBlocks L C) (overwrite D) ↔
      Positive (height L) (shortBlocks L C) (overwrite (D ∩ target L)) :=
  positive_iff_of_filtered_eq fun h h' => filtered_tuples_congr (filtered_inter L C D h h')

variable [Fintype S] [Fintype U]

/-- Even arbitrary singular exterior matrices cannot yield a false positive
when the mask meets no target position. -/
theorem count_zero_of_disjoint {L : Word H → Block I r} {C D : Finset H}
    (noGrowth : height (Growth.stack L C) ≤ height L) (disj : D ∩ target L = ∅)
    (P : S → U → Projection r) :
    count (height L) (blocks L C) (overwrite D) P = 0 := by
  apply count_zero_of_not_positive (blocks_cap noGrowth)
  rw [positive_inter L C D, disj, overwrite_empty]
  exact not_positive_self (blocks_cap noGrowth)

theorem short_count_zero_of_disjoint {L : Word H → Block I r} {C D : Finset H}
    (noGrowth : height (Growth.stack L C) ≤ height L) (disj : D ∩ target L = ∅)
    (P : S → U → Projection r) :
    count (height L) (shortBlocks L C) (overwrite D) P = 0 := by
  apply count_zero_of_not_positive (short_cap noGrowth)
  rw [short_positive_inter L C D, disj, overwrite_empty]
  exact not_positive_self (short_cap noGrowth)

theorem threshold_bound {w T n : ℕ}
    (width : Fintype.card H ≤ w) (small : 2 ^ (2 * (w + T)) ≤ n) :
    (Fintype.card (Word H) * 2 ^ T) ^ 2 ≤ n := by
  have bound : Fintype.card (Word H) ≤ 2 ^ w := by
    change Fintype.card (H → Bool) ≤ 2 ^ w
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) width
  calc
    _ ≤ (2 ^ w * 2 ^ T) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ bound) _
    _ = 2 ^ (2 * (w + T)) := by rw [← pow_add, ← pow_mul, Nat.mul_comm (w + T)]
    _ ≤ n := small

variable [Nonempty S] [Nonempty U]

/-- The ideal comparison at threshold `2^(-2(w+T))` or lower is determined
by the projected mask. The right side uses no exterior data. -/
theorem mask_iff {L : Word H → Block I r} {C : Finset H} {P : S → U → Projection r}
    {w T n : ℕ} (noGrowth : height (Growth.stack L C) ≤ height L)
    (width : Fintype.card H ≤ w)
    (dense : Fintype.card (S × U) ≤ 2 ^ T * ∑ s, (good (P s)).card)
    (small : 2 ^ (2 * (w + T)) ≤ n) (D : Finset H) :
    Fintype.card (Word H × Word H × S × U × U) ≤
      n * count (height L) (blocks L C) (overwrite D) P ↔
      Positive (height L) (blocks L C) (overwrite (D ∩ target L)) := by
  rw [threshold_iff (blocks_cap noGrowth) dense (threshold_bound width small)]
  exact positive_inter L C D

/-- The same guarantee holds with local witnesses of bounded size. -/
theorem short_mask_iff {L : Word H → Block I r} {C : Finset H} {P : S → U → Projection r}
    {w T n : ℕ} (noGrowth : height (Growth.stack L C) ≤ height L)
    (width : Fintype.card H ≤ w)
    (dense : Fintype.card (S × U) ≤ 2 ^ T * ∑ s, (good (P s)).card)
    (small : 2 ^ (2 * (w + T)) ≤ n) (D : Finset H) :
    Fintype.card (Word H × Word H × S × U × U) ≤
      n * count (height L) (shortBlocks L C) (overwrite D) P ↔
      Positive (height L) (shortBlocks L C) (overwrite (D ∩ target L)) := by
  rw [threshold_iff (short_cap noGrowth) dense (threshold_bound width small)]
  exact short_positive_inter L C D

end Direct.Section.Mask
