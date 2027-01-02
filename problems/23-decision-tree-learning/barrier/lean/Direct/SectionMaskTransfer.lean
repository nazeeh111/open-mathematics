import Direct.SectionMaskEstimate
import Direct.SectionTransferRates

/-!
# From a negative comparison to the common-transfer hypothesis

For an exterior component, keep the two internal seeds and draw the remaining
exterior words independently. The component assignments index blocks of the
reading. No common rank cap on these blocks is needed. If no local window
reaches the sample threshold, the ideal comparison is rare. Conditioning on
the same internal word twice and retaining a fixed tuple of rows gives the
comparison bound used by the transfer argument.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

variable {H U C I J X : Type} [Fintype J]

/-- Stack the short blocks of one reading. -/
def table (k : ℕ) (M : H → U → C → Matrix I J ℚ) (h : H) (u : U) :=
  filtered k (tuples k (M h u))

variable [Fintype H] [Fintype U]

/-- For this mask there are no shared coordinates outside the internal part
and the component. Both remaining exterior words are independent. -/
def externalWindow (k : ℕ) (M : H → U → C → Matrix I J ℚ) (mix : H → H → H)
    (a : Witness k C I) : Finset ((H × H) × U × U) :=
  univ.filter fun ⟨⟨h, h'⟩, u, v⟩ =>
    rowRank (window k (M h u) (M (mix h h') v) a) = k + 1

variable [Fintype C] [Fintype I]

theorem external_cover (k : ℕ) (M : H → U → C → Matrix I J ℚ) (mix : H → H → H) :
    Transfer.failures k (table k M) mix = univ.biUnion (externalWindow k M mix) := by
  ext z
  obtain ⟨⟨h, h'⟩, u, v⟩ := z
  simp only [Transfer.failures, mem_biUnion, mem_univ, true_and, externalWindow, mem_filter]
  exact test_iff_window k (M h u) (M (mix h h') v)

variable [Fintype X]

def externalTest (k n : ℕ) (M : H → U → C → Matrix I J ℚ) (mix : H → H → H)
    (draw : X → (H × H) × U × U) : Prop :=
  ∃ a, Fintype.card X ≤ n * observedCount draw (externalWindow k M mix a)

variable [Nonempty H] [Nonempty U] {k n : ℕ} {M A : H → U → C → Matrix I J ℚ}
    {mix : H → H → H} {draw : X → (H × H) × U × U}

/-- The bound on the whole union uses only one accuracy guarantee per fixed
window and is valid even on erroneous histories. -/
theorem failures_of_rejection
    (acc : ∀ a, Accurate n draw (externalWindow k M mix a))
    (no : ¬ externalTest k n M mix draw) :
    n * (Transfer.failures k (table k M) mix).card ≤
      2 * Fintype.card (Witness k C I) * Fintype.card ((H × H) × U × U) := by
  have small (a : Witness k C I) :
      n * (externalWindow k M mix a).card ≤ 2 * Fintype.card ((H × H) × U × U) := by
    exact (lt_of_not_ge fun high => no ⟨a, (acc a).complete high⟩).le
  rw [external_cover]
  calc
    _ ≤ n * ∑ a, (externalWindow k M mix a).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ a, n * (externalWindow k M mix a).card := mul_sum _ _ _
    _ ≤ ∑ _ : Witness k C I, 2 * Fintype.card ((H × H) × U × U) :=
      sum_le_sum fun a _ => small a
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ac_rfl

omit [Fintype C] [Fintype I] [Nonempty H] [Nonempty U] in
private theorem restore (k : ℕ) (mix : H → H → H) {B : Finset U}
    (clean : ∀ h u, u ∉ B → M h u = A h u) (few : n * B.card ≤ Fintype.card U) :
    n * (Transfer.failures k (table k A) mix).card ≤
      n * (Transfer.failures k (table k M) mix).card + 2 * Fintype.card ((H × H) × U × U) := by
  let bad := B ×ˢ (univ : Finset U) ∪ (univ : Finset U) ×ˢ B
  have rare : n * bad.card ≤ 2 * (Fintype.card U * Fintype.card U) := by
    refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
    rw [card_product, card_product, card_univ, Nat.mul_comm (Fintype.card U) B.card,
      Nat.mul_add, ← Nat.mul_assoc, two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ few) (Nat.mul_le_mul_right _ few)
  have cover : Transfer.failures k (table k A) mix ⊆
      Transfer.failures k (table k M) mix ∪ (univ : Finset (H × H)) ×ˢ bad := by
    rintro ⟨⟨h, h'⟩, u, v⟩ hit
    by_cases hu : u ∈ B
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,
        mem_union_left _ (mem_product.mpr ⟨hu, mem_univ _⟩)⟩)
    by_cases hv : v ∈ B
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,
        mem_union_right _ (mem_product.mpr ⟨mem_univ _, hv⟩)⟩)
    apply mem_union_left
    simpa only [Transfer.failures, mem_filter, table, clean h u hu, clean (mix h h') v hv]
      using hit
  refine (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans ?_
  rw [Nat.mul_add, card_product, card_univ, Nat.mul_left_comm n (Fintype.card (H × H))]
  apply Nat.add_le_add_left
  rw [Fintype.card_prod (α := H × H), Fintype.card_prod (α := U), Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ rare

/-- A wrong exterior word may affect every block and every internal setting.
The ideal failure probability is at most twice the witness count plus two,
divided by the reciprocal threshold `n`. -/
theorem ideal_failures_of_rejection {B : Finset U}
    (clean : ∀ h u, u ∉ B → M h u = A h u) (few : n * B.card ≤ Fintype.card U)
    (acc : ∀ a, Accurate n draw (externalWindow k M mix a))
    (no : ¬ externalTest k n M mix draw) :
    n * (Transfer.failures k (table k A) mix).card ≤
      2 * (Fintype.card (Witness k C I) + 1) * Fintype.card ((H × H) × U × U) := by
  refine (restore k mix clean few).trans ?_
  rw [Nat.mul_add 2, Nat.mul_one, Nat.add_mul]
  exact Nat.add_le_add_right (failures_of_rejection acc no) _

/-- The selected tuple can be fixed after the comparison. This supplies the
pair-count premise of `Transfer.transfer_at_rates` for the gated blocks. -/
theorem conditioned_pairs {B : Finset U} {R S : ℕ}
    (clean : ∀ h u, u ∉ B → M h u = A h u) (few : n * B.card ≤ Fintype.card U)
    (acc : ∀ a, Accurate n draw (externalWindow k M mix a))
    (no : ¬ externalTest k n M mix draw)
    (budget : 2 * (Fintype.card (Witness k C I) + 1) *
      (Fintype.card (H × H) * (R * S)) ≤ n)
    (h : H) (diag : mix h h = h) (d : Fin k → I) :
    R * S * (Transfer.badPairs (fun c u => gate k (pick (A h u c) d))).card ≤
      Fintype.card U * Fintype.card U := by
  have bound := ideal_failures_of_rejection clean few acc no
  apply Transfer.condition_pairs (A := table k A) (mix := mix)
    (n := Fintype.card (H × H) * (R * S)) h diag (fun c i => ((c, d), i))
      (fun _ _ _ => rfl) _ le_rfl
  rw [Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2)
    (Nat.succ_pos (Fintype.card (Witness k C I))))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ budget).trans bound

end Direct.Section.Mask
