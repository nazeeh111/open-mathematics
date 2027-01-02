import Direct.SectionMaskSample
import Mathlib.Data.Fintype.Powerset

/-!
# One sample for all masks and all internal components

Draw two complete words. Each mask discards the second word outside the
mask. The resulting seeds have the required uniform marginals for every
mask. A union bound over components, masks and local witnesses makes the
conclusion apply to adaptive choices at this stage.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

section Projection

variable {Ω Z V X : Type} [Fintype Ω] [Fintype Z] [Fintype V] [Fintype X]

/-- Lift an event through a projection with equal-size fibers. -/
private def liftEvent (e : V ≃ Ω × Z) (E : Finset Ω) : Finset V :=
  univ.filter fun v => (e v).1 ∈ E

omit [Fintype Ω] in
private theorem lift_card (e : V ≃ Ω × Z) (E : Finset Ω) :
    (liftEvent e E).card = E.card * Fintype.card Z := by
  rw [← card_univ, ← card_product]
  refine card_bij' (fun v _ => e v) (fun p _ => e.symm p) ?_ ?_
    (fun v _ => e.symm_apply_apply v) (fun p _ => e.apply_symm_apply p)
  · intro v hv
    exact mem_product.mpr ⟨(mem_filter.mp hv).2, mem_univ _⟩
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, by rw [e.apply_symm_apply]; exact (mem_product.mp hp).1⟩

private theorem accurate_projection [Nonempty Z] {e : V ≃ Ω × Z}
    {E : Finset Ω} {draw : X → V} {n : ℕ} (h : Accurate n draw (liftEvent e E)) :
    Accurate n (fun x => (e (draw x)).1) E := by
  have obs : observedCount draw (liftEvent e E) =
      observedCount (fun x => (e (draw x)).1) E := by
    simp only [observedCount, liftEvent, mem_filter, mem_univ, true_and]
  rw [Accurate, obs, lift_card, Fintype.card_congr e, Fintype.card_prod] at h
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Z))
    rw [Nat.add_mul]
    convert h.1 using 1 <;> ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Z))
    rw [Nat.add_mul]
    convert h.2 using 1 <;> ac_rfl

end Projection

open Growth (Word Block Projection height target entries wrongColumn)

variable {H I Y X : Type} {r : ℕ}

/-- The independent pair of full internal and exterior words. -/
abbrev FullSeeds (H Y : Type) := Word H × Word H × Word Y × Word Y

/-- Split off exactly the unused exterior bits of the second draw. -/
def splitSeed (E : Finset Y) : FullSeeds H Y ≃ Seeds H E × Shared E where
  toFun := fun ⟨h, h', y, y'⟩ =>
    ((h, h', ((merge E).symm y).1, ((merge E).symm y).2, ((merge E).symm y').2),
      ((merge E).symm y').1)
  invFun := fun ⟨⟨h, h', s, u, v⟩, s'⟩ => (h, h', merge E (s, u), merge E (s', v))
  left_inv := by
    rintro ⟨h, h', y, y'⟩
    simp
  right_inv := by
    rintro ⟨⟨h, h', s, u, v⟩, s'⟩
    simp

/-- A component, the masks on the two parts of the word and one window. -/
abbrev Index (k : ℕ) (H I Y : Type) :=
  Σ C : Finset H, Finset H × Finset Y × Witness k (Word C) I

def windowBound (r w : ℕ) : ℕ := (r * 2 ^ ((r + 1) * w)) ^ (r + 1)

variable [Fintype H] [Fintype I] [Fintype Y]

theorem component_bound {k w : ℕ} (hr : 0 < r) (hk : k ≤ r)
    (width : Fintype.card H ≤ w) (rows : Fintype.card I ≤ 2 ^ w) (C : Finset H) :
    Fintype.card (Witness k (Word C) I) ≤ windowBound r w := by
  apply witness_count_le hr hk _ rows
  change Fintype.card (C → Bool) ≤ 2 ^ w
  rw [Fintype.card_fun, Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide)
    ((Fintype.card_le_of_injective (Subtype.val : C → H) Subtype.val_injective).trans width)

theorem index_bound {k w : ℕ} (hr : 0 < r) (hk : k ≤ r)
    (width : Fintype.card H ≤ w) (rows : Fintype.card I ≤ 2 ^ w) :
    Fintype.card (Index k H I Y) ≤
      2 ^ (Fintype.card H + Fintype.card H + Fintype.card Y) * windowBound r w := by
  unfold Index
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Finset H, Fintype.card (Finset H) * (Fintype.card (Finset Y) * windowBound r w) := by
      apply sum_le_sum
      intro C _
      rw [Fintype.card_prod, Fintype.card_prod]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (component_bound hr hk width rows C))
    _ = _ := by
      rw [sum_const, card_univ, smul_eq_mul, Fintype.card_finset, Fintype.card_finset,
        pow_add, pow_add]
      ac_rfl

private def allWindows (k : ℕ) (M : Word H → Word Y → Block I r) :
    Index k H I Y → Finset (FullSeeds H Y) :=
  fun ⟨C, D, E, a⟩ => liftEvent (splitSeed E) (windowEvent k M C D E a)

variable [Fintype X]

/-- The true internal comparisons that must be correct for every choice of
the component and both masks. Only the component is required to have no growth. -/
def AllCorrect (L : Word H → Block I r) (M : Word H → Word Y → Block I r)
    (n : ℕ) (draw : X → FullSeeds H Y) : Prop :=
  ∀ C, height (Growth.stack L C) ≤ height L → ∀ D E,
    (sampled (height L) n M C D E (fun x => (splitSeed E (draw x)).1) ↔
      Positive (height L) (shortBlocks L C) (overwrite (D ∩ target L)))

omit [Fintype I] in
theorem AllCorrect.reject {L : Word H → Block I r} {M : Word H → Word Y → Block I r}
    {n : ℕ} {draw : X → FullSeeds H Y} (ok : AllCorrect L M n draw)
    {C D : Finset H} (cap : height (Growth.stack L C) ≤ height L)
    (disj : D ∩ target L = ∅) (E : Finset Y) :
    ¬ sampled (height L) n M C D E (fun x => (splitSeed E (draw x)).1) := by
  rw [ok C cap D E, disj, overwrite_empty]
  exact not_positive_self (short_cap cap)

omit [Fintype I] in
/-- Every newly observed implication on the successful sample points
to a previously unmasked target position. -/
theorem AllCorrect.new_target {L : Word H → Block I r} {M : Word H → Word Y → Block I r}
    {n : ℕ} {draw : X → FullSeeds H Y} (ok : AllCorrect L M n draw)
    {C D : Finset H} {E E' : Finset Y} {i : H}
    (cap : height (Growth.stack L C) ≤ height L)
    (no : ¬ sampled (height L) n M C D E (fun x => (splitSeed E (draw x)).1))
    (yes : sampled (height L) n M C (insert i D) E' (fun x => (splitSeed E' (draw x)).1)) :
    i ∈ target L ∧ i ∉ D := by
  rw [ok C cap D E] at no
  rw [ok C cap (insert i D) E'] at yes
  have ne : D ∩ target L ≠ insert i D ∩ target L := fun eq => no (by rw [eq]; exact yes)
  constructor
  · by_contra invisible
    apply ne
    ext j
    by_cases hj : j = i <;> simp [hj, invisible]
  · intro mem
    exact ne (by rw [insert_eq_of_mem mem])

/-- A sufficient exponent in the sample budget for failure probability
at most `2^(-z)`. The input dimension enters linearly. -/
theorem sample_margin (h y r w z : ℕ) :
    2 * (2 ^ (h + h + y) * windowBound r w) * 2 ^ z ≤
      2 ^ (1 + (h + h + y + (r + (r + 1) * w) * (r + 1)) + z) := by
  have bound : windowBound r w ≤ 2 ^ ((r + (r + 1) * w) * (r + 1)) := by
    rw [pow_mul, pow_add (2 : ℕ) r ((r + 1) * w)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _
  rw [pow_add (2 : ℕ) (1 + _) z, pow_add (2 : ℕ) 1 _, pow_one,
    pow_add (2 : ℕ) (h + h + y) ((r + (r + 1) * w) * (r + 1))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound))

variable [Nonempty X] [DecidableEq X]

/-- With failure probability at most `1/t` for positive `t`, all internal
components with no rank growth and all masks are answered correctly. The
sample size depends logarithmically on the count of windows through `b`. -/
theorem simultaneous {f g : I → Word H → Word Y → Fin r → Bool}
    {L : Word H → Block I r} {P : Word Y → Projection r} {w T n b t : ℕ}
    (factor : ∀ h y, entries g h y = L h * P y) (hr : 0 < r)
    (width : Fintype.card H ≤ w) (rows : Fintype.card I ≤ 2 ^ w)
    (dense : Fintype.card (Word Y) ≤ 2 ^ T * (Growth.good P).card)
    (room : 2 * (2 * 2 ^ (2 * (w + T))) * (windowBound r w + 1) ≤ n)
    (few : 2 * n * (2 * ∑ j, (wrongColumn f g j).card) < Fintype.card (Word Y))
    (size : 64 * (2 * n) ^ 2 * b ≤ Fintype.card X)
    (margin : 2 * (2 ^ (Fintype.card H + Fintype.card H + Fintype.card Y) *
      windowBound r w) * t ≤ 2 ^ b) :
    t * (univ.filter fun draw : X → FullSeeds H Y => ¬ AllCorrect L (entries f) n draw).card ≤
      Fintype.card (X → FullSeeds H Y) := by
  have pos : 0 < n := lt_of_lt_of_le (by positivity) room
  have cap := index_bound (Y := Y) hr (Growth.height_le L) width rows
  have limits := (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 cap)).trans margin
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (inaccurate_count (allWindows (height L) (entries f)) pos size limits)
  intro draw miss
  refine mem_filter.mpr ⟨mem_univ _, fun accurate => (mem_filter.mp miss).2 ?_⟩
  intro C noGrowth D E
  have localBound := component_bound hr (Growth.height_le L) width rows C
  have budget := (Nat.mul_le_mul_left _ (Nat.succ_le_succ localBound)).trans room
  apply sampled_iff factor noGrowth width dense budget few
  intro a
  exact accurate_projection (e := splitSeed E) (accurate ⟨C, D, E, a⟩)

end Direct.Section.Mask
