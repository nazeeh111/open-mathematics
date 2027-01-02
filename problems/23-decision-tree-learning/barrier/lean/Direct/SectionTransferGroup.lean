import Direct.SectionTransferChain
import Direct.SectionTransferWeight

/-!
# The weight bound for one group of rejected components

The component assignments form a product of finite sets `C a`. Each
component has at most `2^w` assignments. The entire group shares a tested
matrix function `B` and a raw matrix function `G`. The hypotheses count
full words, failed comparisons, and changes of the tested matrix. They
also bound per-entry changes of the raw matrix along component paths.

`group_bound` proves the one-group contribution in (7). Only a subfamily
of size one larger than the entry change budget is ever varied at once.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Transfer

variable {A V I J K : Type} [LinearOrder A] [Fintype A] {C : A → Type}
    [∀ a, Fintype (C a)] [Fintype V] [Nonempty V] [Fintype I]
    {B : Point C × V → Matrix I J ℚ} {T : ℕ}

/-- A component has some assignment whose conditional mass on the full
event is at most half its uniform mass. -/
def deficient (B : Point C × V → Matrix I J ℚ) : Finset A :=
  univ.filter fun a => ∃ c, 2 * Fintype.card (C a) * #(fullFiber (block B a) c) ≤ #(fullWords B)

theorem deficient_weight (z : Point C)
    (dense : Fintype.card (Point C × V) ≤ 2 ^ T * #(fullWords B)) :
    (∑ a ∈ deficient B, (Fintype.card (C a) : ℝ)⁻¹) ≤ 8 * (T : ℝ) := by
  have witness (a : A) : ∃ c, a ∈ deficient B →
      2 * Fintype.card (C a) * #(fullFiber (block B a) c) ≤ #(fullWords B) := by
    by_cases ha : a ∈ deficient B
    · obtain ⟨c, hc⟩ := (mem_filter.mp ha).2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨z a, fun h => False.elim (ha h)⟩
  choose c hc using witness
  apply deficit_sum dense _ c
  intro a ha
  rw [fullFiber_count]
  exact hc a ha

variable [Fintype J] [Fintype K] [DecidableEq I]
    {G : Point C × V → Matrix I K ℚ} {z : Point C} {S b m w : ℕ}

/-- The number of components whose every assignment has more than half
its uniform mass is bounded by the total number of raw entry changes. -/
theorem regular_count (readout : Matrix I K ℚ → Matrix I J ℚ)
    (read : ∀ p, B p = readout (G p)) (bound : BoundedChanges G z b)
    (dense : Fintype.card (Point C × V) ≤ 2 ^ T * #(fullWords B))
    (σ : ∀ a, C a → C a)
    (pairs : ∀ a, 2 ^ T * S * #(badPairs (block B a)) ≤
      Fintype.card (Rest C V a) * Fintype.card (Rest C V a))
    (many : ∀ a, Fintype.card (C a × Rest C V a) < S * #(changes (block B a) (σ a)))
    (half : 2 * 2 ^ T ≤ S) (width : ∀ a, Fintype.card (C a) ≤ 2 ^ w)
    (enough : b * Fintype.card I * Fintype.card K < m)
    (margin : 2 ^ T * (m * 2 ^ (m * w)) < S) :
    #((deficient B)ᶜ) ≤ b * Fintype.card I * Fintype.card K := by
  by_contra too_many
  obtain ⟨s, sub, size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.mp too_many))
  have nle : #s ≤ m := size.trans_le enough
  have volume : (∏ a ∈ s, Fintype.card (C a)) ≤ 2 ^ (m * w) := by
    calc
      _ ≤ ∏ _ ∈ s, 2 ^ w :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun a _ => width a)
      _ = 2 ^ (#s * w) := by rw [prod_const, ← pow_mul, mul_comm w]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ nle)
  have fit := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul nle volume)) margin
  rcases count_or_deficit s readout read bound dense σ pairs many half fit with le | ⟨a, ha, c, hc⟩
  · rw [size] at le
    exact Nat.not_succ_le_self _ le
  · exact (mem_compl.mp (sub ha)) (mem_filter.mpr ⟨mem_univ _, c, hc⟩)

/-- The total reciprocal assignment count in one group is at most
`8T + b k r`, with `k` rows and `r` raw columns. The tested column
type can differ from the raw column type. -/
theorem group_bound (readout : Matrix I K ℚ → Matrix I J ℚ)
    (read : ∀ p, B p = readout (G p)) (bound : BoundedChanges G z b)
    (dense : Fintype.card (Point C × V) ≤ 2 ^ T * #(fullWords B))
    (σ : ∀ a, C a → C a)
    (pairs : ∀ a, 2 ^ T * S * #(badPairs (block B a)) ≤
      Fintype.card (Rest C V a) * Fintype.card (Rest C V a))
    (many : ∀ a, Fintype.card (C a × Rest C V a) < S * #(changes (block B a) (σ a)))
    (half : 2 * 2 ^ T ≤ S) (width : ∀ a, Fintype.card (C a) ≤ 2 ^ w)
    (enough : b * Fintype.card I * Fintype.card K < m)
    (margin : 2 ^ T * (m * 2 ^ (m * w)) < S) :
    (∑ a, (Fintype.card (C a) : ℝ)⁻¹) ≤
      8 * (T : ℝ) + ↑(b * Fintype.card I * Fintype.card K) := by
  have count := regular_count readout read bound dense σ pairs many half width enough margin
  rw [← sum_add_sum_compl (deficient B)]
  refine add_le_add (deficient_weight z dense) ?_
  calc
    _ ≤ ∑ _a ∈ (deficient B)ᶜ, (1 : ℝ) := by
      apply sum_le_sum
      intro a _
      apply inv_le_one_of_one_le₀
      exact_mod_cast (show 1 ≤ Fintype.card (C a) from Fintype.card_pos_iff.mpr ⟨z a⟩)
    _ = (#((deficient B)ᶜ) : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr count

end Direct.Section.Transfer
