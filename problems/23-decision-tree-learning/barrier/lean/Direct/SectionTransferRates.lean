import Direct.SectionTransferCount

/-!
# Conditioning the comparison and using reciprocal rates

The two internal words are `h` and `mix h h'`. The remaining exterior
words are independent. To obtain (8), keep one internal seed pair and
take the same rows from each half of the comparison. The row selector
can include a fixed ordered tuple as part of each selected row index.

With reciprocal full density `R` and reciprocal allowed failure `S`,
`condition_pairs` supplies the comparison hypothesis of `transfer_at_rates`.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Transfer

variable {H K C U I J : Type*} [Fintype H] [Fintype U] [Fintype I] [Fintype J]
    {A : H → U → Matrix K J ℚ} {B : C → U → Matrix I J ℚ}
    {mix : H → H → H}

/-- All four seeds are counted before the internal words are fixed. -/
def failures (k : ℕ) (A : H → U → Matrix K J ℚ) (mix : H → H → H) :
    Finset ((H × H) × (U × U)) :=
  univ.filter fun p => k < rowRank
    (pair (A p.1.1 p.2.1) (A (mix p.1.1 p.1.2) p.2.2))

theorem selected_pairs_le (h : H) (diag : mix h h = h) (sel : C → I → K)
    (pick : ∀ c u i, (B c u).row i = (A h u).row (sel c i)) :
    #(badPairs B) ≤ #(failures (Fintype.card I) A mix) := by
  have rank (u v : U) : rowRank (joint B u v) ≤ rowRank (pair (A h u) (A h v)) := by
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨⟨c, i⟩, rfl⟩
    refine ⟨sel c i, ?_⟩
    funext j
    cases j with
    | inl j => exact congrFun (pick c u i).symm j
    | inr j => exact congrFun (pick c v i).symm j
  apply card_le_card_of_injOn (fun uv => ((h, h), uv))
  · rintro ⟨u, v⟩ hu
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change Fintype.card I < rowRank (pair (A h u) (A (mix h h) v))
    rw [diag]
    exact lt_of_lt_of_le (mem_filter.mp hu).2 (rank u v)
  · exact fun _ _ _ _ e => congrArg Prod.snd e

/-- If the original failure fraction is at most `1/n`, conditioning both
internal seeds costs at most the number of ordered internal seed pairs. -/
theorem condition_pairs (h : H) (diag : mix h h = h) (sel : C → I → K)
    (pick : ∀ c u i, (B c u).row i = (A h u).row (sel c i))
    {n R S : ℕ} (rare : n * #(failures (Fintype.card I) A mix) ≤
      Fintype.card ((H × H) × (U × U)))
    (budget : Fintype.card (H × H) * (R * S) ≤ n) :
    R * S * #(badPairs B) ≤ Fintype.card U * Fintype.card U := by
  letI : Nonempty H := ⟨h⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := H × H))
  simpa only [Fintype.card_prod, Nat.mul_assoc] using
    (Nat.mul_le_mul budget (selected_pairs_le h diag sel pick)).trans rare

variable [DecidableEq I] {c₀ : C} {u₀ : U} {D : C → Matrix I I ℚ}

/-- A step between distinct transfer matrices changes the block. When the
destination multiplier is invertible, the next step can start at full rank. -/
theorem Common.move (law : Common B c₀ u₀ D) {c d : C} {u : U}
    (good : u ∉ bad B u₀) (full : rowRank (B c u) = Fintype.card I)
    (unit : IsUnit (D d)) (diff : D c ≠ D d) :
    rowRank (B d u) = Fintype.card I ∧ B c u ≠ B d u := by
  obtain ⟨ranks, eq⟩ := law.propagate ((law.test u).mpr ((law.good_iff u).mp good)) ⟨c, full⟩
  exact ⟨(ranks d).mpr unit, fun same => diff ((eq c d).mp same)⟩

variable [Fintype C]

/-- A singular assignment has conditional mass at most `R/S` times its
uniform mass. The assignment probability cancels in the relative bound. -/
theorem Common.singular_rate (law : Common B c₀ u₀ D) {c : C} {R S : ℕ}
    (dense : Fintype.card (C × U) ≤ R * #(fullCells B))
    (rare : S * #(bad B u₀) ≤ Fintype.card U) (singular : ¬ IsUnit (D c)) :
    Fintype.card C * S * #(fullFiber B c) ≤ R * #(fullCells B) := by
  rw [Fintype.card_prod] at dense
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _
    (card_le_card (law.singular singular))).trans rare)).trans dense

variable [Nonempty C] [Nonempty U]

/-- Full probability at least `1/R`, pair failure probability at most
`1/(R*S)` and change probability greater than `1/S` yield a single
exceptional set of density at most `1/S`. The last implication bounds the
mass of each singular assignment conditional on full rank. -/
theorem transfer_at_rates {R S : ℕ} {σ : C → C}
    (dense : Fintype.card (C × U) ≤ R * #(fullCells B))
    (pairs : R * S * #(badPairs B) ≤ Fintype.card U * Fintype.card U)
    (many : Fintype.card (C × U) < S * #(changes B σ))
    (margin : 2 * R ≤ S) :
    ∃ c₀ u₀ D, Common B c₀ u₀ D ∧ S * #(bad B u₀) ≤ Fintype.card U ∧
      (∃ c, D c ≠ D (σ c)) ∧
      ∀ c, ¬ IsUnit (D c) → 2 * Fintype.card C * #(fullFiber B c) ≤ #(fullCells B) := by
  have pos : 0 < R * #(fullCells B) := Fintype.card_pos.trans_le dense
  have hr : 0 < R := Nat.pos_of_mul_pos_right pos
  have hf : 0 < #(fullCells B) := Nat.pos_of_mul_pos_left pos
  rw [Fintype.card_prod] at dense many
  have scale : S * (Fintype.card C * #(badPairs B)) ≤ #(fullCells B) * Fintype.card U := by
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      _ = Fintype.card C * (R * S * #(badPairs B)) := by ac_rfl
      _ ≤ Fintype.card C * (Fintype.card U * Fintype.card U) := Nat.mul_le_mul_left _ pairs
      _ ≤ R * (#(fullCells B) * Fintype.card U) := by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ dense
  have change : Fintype.card C * (Fintype.card C * #(badPairs B)) <
      #(fullCells B) * #(changes B σ) := by
    apply Nat.lt_of_mul_lt_mul_left (a := S)
    rw [mul_left_comm S (Fintype.card C), mul_left_comm S #(fullCells B)]
    exact (Nat.mul_le_mul_left _ scale).trans_lt
      (by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left many hf)
  have half : 2 * Fintype.card C * (Fintype.card C * #(badPairs B)) ≤
      #(fullCells B) * #(fullCells B) := by
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      _ = Fintype.card C * (2 * R * (Fintype.card C * #(badPairs B))) := by ac_rfl
      _ ≤ Fintype.card C * (#(fullCells B) * Fintype.card U) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ margin).trans scale)
      _ ≤ R * (#(fullCells B) * #(fullCells B)) := by
        rw [mul_left_comm (Fintype.card C), mul_left_comm R]
        exact Nat.mul_le_mul_left _ dense
  obtain ⟨c, u, D, law, bound, rest⟩ := transfer_dichotomy change half
  refine ⟨c, u, D, law, ?_, rest⟩
  apply Nat.le_of_mul_le_mul_left _ hf
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ bound).trans scale

end Direct.Section.Transfer
