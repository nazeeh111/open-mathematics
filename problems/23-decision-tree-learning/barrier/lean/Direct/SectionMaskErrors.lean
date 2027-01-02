import Direct.SectionMaskVisible

/-!
# Robustness of the comparison to erroneous matrix readings

An incorrect exterior word can affect either side of a draw. The two
sides can share bits, so the error bound uses a union bound on the
marginals. A mask answer is exact when the ideal witness mass is at least
twice the threshold and the error bound is strictly below the threshold.
All counts here are over the full uniform seed space.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

variable {H C I J S U : Type} [Fintype J]

/-- The ideal blocks for comparison with the supplied readings. -/
def ideal (L : H → C → Matrix I J ℚ) (P : S → U → Matrix J J ℚ)
    (h : H) (s : S) (u : U) (c : C) : Matrix I J ℚ :=
  L h c * P s u

variable [Fintype S] [Fintype U] [Fintype H]

/-- Rank comparison on the supplied readings. An input specifies the two
internal seeds, the shared exterior bits and the two fresh exterior words. -/
def samples (k : ℕ) (M : H → S → U → C → Matrix I J ℚ) (mix : H → H → H) :
    Finset (H × H × S × U × U) :=
  univ.filter fun ⟨h, h', s, u, v⟩ =>
    k < rowRank (pair (filtered k (M h s u)) (filtered k (M (mix h h') s v)))

theorem samples_ideal (k : ℕ) (L : H → C → Matrix I J ℚ) (mix : H → H → H)
    (P : S → U → Matrix J J ℚ) :
    (samples k (ideal L P) mix).card = count k L mix P := by
  simp only [samples, count, hits, card_filter, Fintype.sum_prod_type, observed]
  rfl

/-- Either endpoint can be in the exceptional set, with the same shared seed. -/
private def badPairs (B : Finset (S × U)) : Finset (S × U × U) :=
  ((B ×ˢ (univ : Finset U)).image (fun p => (p.1.1, p.1.2, p.2))) ∪
  ((B ×ˢ (univ : Finset U)).image (fun p => (p.1.1, p.2, p.1.2)))

omit [Fintype S] in
private theorem badPairs_le (B : Finset (S × U)) :
    (badPairs B).card ≤ 2 * (B.card * Fintype.card U) := by
  rw [two_mul, ← card_univ, ← card_product]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

private def badSeeds (H : Type) [Fintype H] (B : Finset (S × U)) :
    Finset (H × H × S × U × U) :=
  univ ×ˢ univ ×ˢ badPairs B

private theorem samples_bound {M N : H → S → U → C → Matrix I J ℚ}
    {B : Finset (S × U)} (clean : ∀ h s u, (s, u) ∉ B → M h s u = N h s u)
    (k : ℕ) (mix : H → H → H) :
    (samples k M mix).card ≤ (samples k N mix).card + (badSeeds H B).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  rintro ⟨h, h', s, u, v⟩ hit
  by_cases left : (s, u) ∈ B
  · apply mem_union_right
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_union_left _
      (mem_image.mpr ⟨((s, u), v), mem_product.mpr ⟨left, mem_univ _⟩, rfl⟩)⟩⟩
  by_cases right : (s, v) ∈ B
  · apply mem_union_right
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_union_right _
      (mem_image.mpr ⟨((s, v), u), mem_product.mpr ⟨right, mem_univ _⟩, rfl⟩)⟩⟩
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  change k < rowRank (pair (filtered k (N h s u)) (filtered k (N (mix h h') s v)))
  rw [← clean h s u left, ← clean (mix h h') s v right]
  exact (mem_filter.mp hit).2

variable [Nonempty U] [Nonempty H]

private theorem badSeeds_small {n : ℕ} {B : Finset (S × U)}
    (few : n * (2 * B.card) < Fintype.card (S × U)) :
    n * (badSeeds H B).card < Fintype.card (H × H × S × U × U) := by
  simp only [badSeeds, card_product, card_univ, Fintype.card_prod]
  rw [Nat.mul_left_comm n, Nat.mul_left_comm n]
  apply Nat.mul_lt_mul_of_pos_left _ Fintype.card_pos
  apply Nat.mul_lt_mul_of_pos_left _ Fintype.card_pos
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (badPairs_le B)) ?_
  rw [Fintype.card_prod] at few
  simpa only [Nat.mul_assoc] using
    Nat.mul_lt_mul_of_pos_right few (Fintype.card_pos (α := U))

variable [Nonempty S]

/-- On all nonexceptional exterior words the readings factor through the
ideal coefficients. The threshold test uses only the readings. -/
theorem threshold_off_set {k R n : ℕ} {L : H → C → Matrix I J ℚ}
    {M : H → S → U → C → Matrix I J ℚ} {P : S → U → Matrix J J ℚ}
    {B : Finset (S × U)} (cap : ∀ h, rowRank (stack (L h)) ≤ k)
    (clean : ∀ h s u, (s, u) ∉ B → M h s u = ideal L P h s u)
    (dense : Fintype.card (S × U) ≤ R * ∑ s, (good (P s)).card)
    (small : 2 * (Fintype.card H * R) ^ 2 ≤ n)
    (few : n * (2 * B.card) < Fintype.card (S × U)) (mix : H → H → H) :
    Fintype.card (H × H × S × U × U) ≤ n * (samples k M mix).card ↔ Positive k L mix := by
  have tiny := badSeeds_small (H := H) few
  constructor
  · intro many
    by_contra no
    have le := samples_bound clean k mix
    rw [samples_ideal, count_zero_of_not_positive cap no P, zero_add] at le
    exact (not_le_of_gt tiny) (many.trans (Nat.mul_le_mul_left n le))
  · intro yes
    have le := samples_bound (fun h s u hu => (clean h s u hu).symm) k mix
    rw [samples_ideal] at le
    have lower := Nat.mul_le_mul_left 2 (count_lower dense yes)
    rw [← Nat.mul_assoc] at lower
    have bound := lower.trans (Nat.mul_le_mul small le)
    rw [Nat.mul_add] at bound
    omega

open Growth (Word Block Projection writeBits height target)

variable {r : ℕ}

omit [Nonempty H] in
/-- All underlying readings need only be correct outside a small set of
pairs. Projection to exterior words pays for every possible internal
overwrite at once, including all assignments to the tested component. -/
theorem short_mask_of_errors {L : Word H → Block I r} {C : Finset H}
    {P : S → U → Projection r} {M : Word H → S → U → Block I r} {w T n : ℕ}
    (noGrowth : height (Growth.stack L C) ≤ height L)
    (width : Fintype.card H ≤ w)
    (dense : Fintype.card (S × U) ≤ 2 ^ T * ∑ s, (good (P s)).card)
    (small : 2 * 2 ^ (2 * (w + T)) ≤ n)
    (few : n * (2 * (univ.filter (fun z : Word H × S × U =>
      M z.1 z.2.1 z.2.2 ≠ L z.1 * P z.2.1 z.2.2)).card) < Fintype.card (S × U))
    (D : Finset H) :
    Fintype.card (Word H × Word H × S × U × U) ≤
      n * (samples (height L)
        (fun h s u => tuples (height L) (fun c => M (writeBits C c h) s u)) (overwrite D)).card ↔
      Positive (height L) (shortBlocks L C) (overwrite (D ∩ target L)) := by
  let errors := univ.filter (fun z : Word H × S × U => M z.1 z.2.1 z.2.2 ≠ L z.1 * P z.2.1 z.2.2)
  have clean (s : S) (u : U) (out : (s, u) ∉ errors.image Prod.snd) (h : Word H) :
      M h s u = L h * P s u := by
    by_contra ne
    exact out (mem_image.mpr ⟨(h, s, u), mem_filter.mpr ⟨mem_univ _, ne⟩, rfl⟩)
  refine Iff.trans (threshold_off_set (B := errors.image Prod.snd) (short_cap noGrowth)
    ?_ dense ?_ ?_ (overwrite D)) (short_positive_inter L C D)
  · intro h s u out
    have eq : (fun c => M (writeBits C c h) s u) =
        (fun c => L (writeBits C c h) * P s u) := funext fun _ => clean s u out _
    rw [eq]
    rfl
  · exact (Nat.mul_le_mul_left 2 (threshold_bound width (le_refl (2 ^ (2 * (w + T)))))).trans small
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 card_image_le)) few

end Direct.Section.Mask
