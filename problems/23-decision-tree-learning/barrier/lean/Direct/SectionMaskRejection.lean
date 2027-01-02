import Direct.SectionMaskBasis
import Direct.SectionMaskSample

/-!
# Sampling a rejected exterior component

A fixed exterior comparison uses a fresh pair of the remaining exterior
words. If the comparison is negative, except on a fraction at most `1/t`
of all samples, one ordered basis from the common catalog meets the three
count bounds for a common transfer. The premises charge all disagreements
before projecting them to the remaining exterior word.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

variable {H I J C U X : Type} [Fintype J] [Fintype U] [Fintype C] {k R S : ℕ}
    {P : C → U → Matrix J J ℚ} {σ : C → C}

/-- All the statistics here refer to the same ordered basis. -/
structure BasisRates (D : Matrix (Fin k) J ℚ) (P : C → U → Matrix J J ℚ) (σ : C → C)
    (R S : ℕ) : Prop where
  full : rowRank D = k
  dense : Fintype.card (C × U) ≤ R * (Transfer.fullCells (basisRead D P)).card
  pairs : R * S * (Transfer.badPairs (basisRead D P)).card ≤ Fintype.card U * Fintype.card U
  many : Fintype.card (C × U) < S * (Transfer.changes (basisRead D P) σ).card

variable [Nonempty C] [Nonempty U]

/-- The transfers vary, and every singular assignment has at most half its
uniform mass conditional on full rank. -/
theorem BasisRates.transfer {D : Matrix (Fin k) J ℚ} (rates : BasisRates D P σ R S)
    (margin : 2 * R ≤ S) :
    ∃ c u F, Transfer.Common (basisRead D P) c u F ∧
      S * (Transfer.bad (basisRead D P) u).card ≤ Fintype.card U ∧
      (∃ a, F a ≠ F (σ a)) ∧
      ∀ a, ¬ IsUnit (F a) → 2 * Fintype.card C * (Transfer.fullFiber (basisRead D P) a).card ≤
        (Transfer.fullCells (basisRead D P)).card :=
  Transfer.transfer_at_rates rates.dense rates.pairs rates.many margin

variable [Fintype H] [Fintype I] {L : H → Matrix I J ℚ}

/-- A single good trial with Boolean entries certifies the size of the catalog
for the whole stage. -/
theorem catalog_of_trial (k : ℕ)
    (dense : Fintype.card (C × U) ≤ R * (good (fun p : C × U => P p.1 p.2)).card)
    (binary : ∀ h c u i j, (L h * P c u) i j = 0 ∨ (L h * P c u) i j = 1) :
    (catalog k L).card ≤ 2 ^ (Fintype.card J * k) := by
  have pos := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le dense)
  obtain ⟨⟨c, u⟩, mem⟩ := card_pos.mp pos
  exact catalog_bound k (V := P c u) (mem_filter.mp mem).2 (fun h => binary h c u)

variable [Nonempty H] [Fintype X] [Nonempty X] [DecidableEq X]

omit [Nonempty C] in
/-- A false rejection is counted only when *no* basis in the catalog
satisfies the desired rates. This is an unconditional bound on the joint
event, without dividing by the probability of rejection. -/
theorem sampled_rejection {n b t : ℕ}
    {M : H → U → C → Matrix I J ℚ} {mix : H → H → H}
    (cap : ∀ h, rowRank (L h) ≤ k) (attain : ∃ h, rowRank (L h) = k)
    (many : Fintype.card H * Fintype.card (C × U) <
      S * ∑ h, (marked k (L h) P σ).card)
    (dense : Fintype.card (C × U) ≤ R * (good (fun p : C × U => P p.1 p.2)).card)
    (few : n * (univ.filter (fun z : (H × C) × U =>
      M z.1.1 z.2 z.1.2 ≠ L z.1.1 * P z.1.2 z.2)).card ≤ Fintype.card U)
    (budget : 2 * (Fintype.card (Witness k C I) + 1) *
      (Fintype.card (H × H) * (R * S)) ≤ n)
    (diag : ∀ h, mix h h = h) (pos : 0 < n)
    (size : 64 * (2 * n) ^ 2 * b ≤ Fintype.card X)
    (margin : 2 * Fintype.card (Witness k C I) * t ≤ 2 ^ b) :
    t * (univ.filter fun draw : X → (H × H) × U × U =>
      ¬ externalTest k n M mix draw ∧ ¬ ∃ D ∈ catalog k L, BasisRates D P σ R S).card ≤
      Fintype.card (X → (H × H) × U × U) := by
  let errors := univ.filter (fun z : (H × C) × U =>
    M z.1.1 z.2 z.1.2 ≠ L z.1.1 * P z.1.2 z.2)
  have clean (h : H) (u : U) (out : u ∉ errors.image Prod.snd) (c : C) :
      M h u c = L h * P c u := by
    by_contra diff
    exact out (mem_image.mpr ⟨((h, c), u), mem_filter.mpr ⟨mem_univ _, diff⟩, rfl⟩)
  have tiny : n * (errors.image Prod.snd).card ≤ Fintype.card U :=
    (Nat.mul_le_mul_left _ card_image_le).trans few
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (inaccurate_count (externalWindow k M mix) pos size margin)
  intro draw fail
  obtain ⟨no, none⟩ := (mem_filter.mp fail).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, fun acc => none ?_⟩
  obtain ⟨h, d, rank, density, pairs, changes⟩ :=
    basis_rates cap attain many dense clean tiny acc no budget diag
  exact ⟨_, pick_mem_catalog h d, rank, density, pairs, changes⟩

end Direct.Section.Mask
