import Direct.SectionGrowthStages

/-!
# Stability of internal recovery under oracle disagreement

Discard exterior words where any entry could be wrong, for the proof only.
Every stack, at every stage, remains exact on the same complement. A threshold
of `1/n` works if the discarded fraction is strictly less than `1/n` and
the ideal witness probability is at least `2/n`. The tests themselves see
only the supplied matrices. This is an exact counting result.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Growth

variable {D H Y : Type*} {r : ℕ} [Fintype H] [Fintype Y]

/-- A single exceptional set of exterior words may affect all internal
words on those fibers. -/
theorem threshold_off_set {P : Y → Projection r} {E : Word H → Y → Prop}
    {S : Finset Y} {w T n : ℕ} (width : Fintype.card H ≤ w)
    (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 * 2 ^ (w + T) ≤ n) (small : n * S.card < Fintype.card Y)
    {p : Prop} (sound : ∀ h y, y ∉ S → E h y → p)
    (complete : p → ∃ h, ∀ y, y ∉ S → rowRank (P y) = r → E h y) :
    Fintype.card (Word H × Y) ≤ n * (pairs E).card ↔ p := by
  constructor
  · intro many
    by_contra! bad
    have sub : pairs E ⊆ (univ : Finset (Word H)) ×ˢ S := by
      rintro ⟨h, y⟩ hit
      refine mem_product.mpr ⟨mem_univ _, ?_⟩
      exact Classical.byContradiction fun out => bad (sound h y out (mem_filter.mp hit).2)
    have le := many.trans (Nat.mul_le_mul_left n (card_le_card sub))
    rw [card_product, card_univ, Fintype.card_prod, Nat.mul_left_comm n] at le
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left small Fintype.card_pos)) le
  · intro hp
    obtain ⟨h, witness⟩ := complete hp
    have clean : (good P \ S).card ≤ (pairs E).card := by
      apply card_le_card_of_injOn (fun y => (h, y))
      · intro y hy
        obtain ⟨goodY, out⟩ := mem_sdiff.mp hy
        exact mem_filter.mpr ⟨mem_univ _, witness y out (mem_filter.mp goodY).2⟩
      · intro _ _ _ _ e
        exact congrArg Prod.snd e
    have cover : good P ⊆ (good P \ S) ∪ S := by
      intro y hy
      by_cases ins : y ∈ S
      · exact mem_union_right _ ins
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, ins⟩)
    have bound : (good P).card ≤ (pairs E).card + S.card :=
      (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_right clean _))
    have mass : Fintype.card (Word H × Y) ≤ 2 ^ (w + T) * (good P).card := by
      unfold Word
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, pow_add, Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) width) dense
    have twice := Nat.mul_le_mul_left 2 mass
    rw [← Nat.mul_assoc] at twice
    have total := twice.trans (Nat.mul_le_mul threshold bound)
    rw [Nat.mul_add] at total
    have tiny : n * S.card < Fintype.card (Word H × Y) := by
      rw [Fintype.card_prod]
      exact small.trans_le (Nat.le_mul_of_pos_left _ Fintype.card_pos)
    omega

variable {L : Word H → Block D r} {P : Y → Projection r} {M : Word H → Y → Block D r}
    {S : Finset Y} {w T n : ℕ}

theorem detectedRank_off_set (exactOn : ∀ h y, y ∉ S → M h y = L h * P y)
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 * 2 ^ (w + T) ≤ n) (small : n * S.card < Fintype.card Y) :
    detectedRank M n = height L := by
  have test (k : ℕ) :
      Fintype.card (Word H × Y) ≤ n * (pairs fun h y => k ≤ rowRank (M h y)).card ↔
        k ≤ height L := by
    apply threshold_off_set width dense threshold small
    · intro h y out hit
      rw [exactOn h y out] at hit
      exact (hit.trans (rowRank_mul_le _ _)).trans (rank_le_height L h)
    · intro le
      obtain ⟨h, eq⟩ := attains_height L
      refine ⟨h, fun y out full => ?_⟩
      rw [exactOn h y out, rowRank_mul_of_full _ full, eq]
      exact le
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    exact (test k).mp (mem_filter.mp hk).2
  · apply Finset.le_sup (f := id) (b := height L)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (height_le L)), (test _).mpr le_rfl⟩

theorem detectedBits_off_set (exactOn : ∀ h y, y ∉ S → M h y = L h * P y)
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 * 2 ^ (w + T) ≤ n) (small : n * S.card < Fintype.card Y) :
    detectedBits M n = target L := by
  ext i
  simp only [detectedBits, mem_filter, mem_univ, true_and,
    detectedRank_off_set exactOn width dense threshold small]
  apply threshold_off_set width dense threshold small
  · intro h y out hit
    rw [exactOn h y out, exactOn (flip i h) y out] at hit
    exact marked_mem hit
  · intro hi
    obtain ⟨h, ok⟩ := mark_witness hi
    refine ⟨h, fun y out full => ?_⟩
    rw [exactOn h y out, exactOn (flip i h) y out]
    exact ok _ full

/-- One exceptional set suffices even though the next stack is selected
using the previous tests. No test needs the exceptional set as input. -/
theorem recovery_off_set (exactOn : ∀ h y, y ∉ S → M h y = L h * P y)
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 * 2 ^ (w + T) ≤ n) (small : n * S.card < Fintype.card Y)
    (full : rowRank (allRows L) = r) (pos : 0 < r) :
    (fun A => A ∪ detectedBits (fun h y => stack (fun z => M z y) A h) n)^[r] ∅ =
      relevant L := by
  have step : (fun A => A ∪ detectedBits (fun h y => stack (fun z => M z y) A h) n) =
      advance L := by
    funext A
    have stacked : ∀ h y, y ∉ S → stack (fun z => M z y) A h = stack L A h * P y := by
      intro h y out
      have same : (fun z => M z y) = fun z => L z * P y := funext fun z => exactOn z y out
      rw [same, stack_mul]
    rw [detectedBits_off_set stacked width dense threshold small, advance]
  rw [step]
  exact recovery full pos

/-- Counting erroneous input matrices before any growth already controls
the exceptional set. Here the budget uses the exterior word count, charging
one error for every pair where at least one matrix entry differs. -/
theorem recovery_of_errors (width : Fintype.card H ≤ w)
    (dense : Fintype.card Y ≤ 2 ^ T * (good P).card) (threshold : 2 * 2 ^ (w + T) ≤ n)
    (errors : n * (pairs fun h y => M h y ≠ L h * P y).card < Fintype.card Y)
    (full : rowRank (allRows L) = r) (pos : 0 < r) :
    (fun A => A ∪ detectedBits (fun h y => stack (fun z => M z y) A h) n)^[r] ∅ =
      relevant L := by
  let bad := pairs fun h y => M h y ≠ L h * P y
  refine recovery_off_set (S := bad.image Prod.snd) ?_ width dense threshold ?_ full pos
  · intro h y out
    by_contra! diff
    apply out
    refine mem_image.mpr ⟨(h, y), ?_, rfl⟩
    simp only [bad, pairs, mem_filter, mem_univ, true_and]
    exact diff
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left n card_image_le) errors

/-- A Boolean trial observed at all assignments of the old row coordinates. -/
def entries (f : D → Word H → Y → Fin r → Bool) (h : Word H) (y : Y) : Block D r :=
  Matrix.of fun d j => if f d h y j then 1 else 0

variable [Fintype D]

def wrongColumn (f g : D → Word H → Y → Fin r → Bool) (j : Fin r) :
    Finset (D × Word H × Y) :=
  univ.filter fun z => f z.1 z.2.1 z.2.2 j ≠ g z.1 z.2.1 z.2.2 j

theorem errors_le_columns (f g : D → Word H → Y → Fin r → Bool) :
    (pairs fun h y => entries f h y ≠ entries g h y).card ≤
      ∑ j, (wrongColumn f g j).card := by
  let U := univ.biUnion (wrongColumn f g)
  have sub : (pairs fun h y => entries f h y ≠ entries g h y) ⊆ U.image Prod.snd := by
    rintro ⟨h, y⟩ hit
    simp only [pairs, mem_filter, mem_univ, true_and] at hit
    have witness : ∃ d j, f d h y j ≠ g d h y j := by
      apply Classical.byContradiction
      intro none
      apply hit
      apply Matrix.ext
      intro d j
      have eq : f d h y j = g d h y j :=
        Classical.byContradiction fun ne => none ⟨d, j, ne⟩
      simp only [entries, Matrix.of_apply, eq]
    obtain ⟨d, j, bad⟩ := witness
    refine mem_image.mpr ⟨(d, h, y), mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩, rfl⟩
    simpa only [wrongColumn, mem_filter, mem_univ, true_and] using bad
  exact (card_le_card sub).trans (card_image_le.trans card_biUnion_le)

/-- A Boolean trial version of the internal recovery statement. The error
hypothesis is the sum of the column disagreement counts from (1), with the
uniform denominator cleared. The selected unit rows certify total rank. -/
theorem recover_trial {f g : D → Word H → Y → Fin r → Bool}
    (factor : ∀ h y, entries g h y = L h * P y)
    (units : ∀ j, ∃ h d, (L h).row d = Pi.single j 1)
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 * 2 ^ (w + T) ≤ n)
    (errors : n * (∑ j, (wrongColumn f g j).card) < Fintype.card Y) (pos : 0 < r) :
    (fun A => A ∪ detectedBits (fun h y => stack (fun z => entries f z y) A h) n)^[r] ∅ =
      relevant L := by
  have full : rowRank (allRows L) = r := by
    refine rowRank_of_units _ ?_
    intro j
    obtain ⟨h, d, e⟩ := units j
    exact ⟨(h, d), e⟩
  refine recovery_of_errors (M := entries f) width dense threshold ?_ full pos
  simp only [← factor]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left n (errors_le_columns f g)) errors

end Direct.Section.Growth
