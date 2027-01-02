import Direct.SectionTransfer

/-!
# Choosing the base of a common transfer

Averaging over full cells avoids rounding a conditional probability.
Write `F` for the number of full cells, `P` for the number of failing pairs
and `b` for the number of failures against the chosen base. Then
`F * b ≤ |C| * P`. Dividing by `|C| * |U|²` gives the product of the full
probability and the conditional failure probability on the left.

`transfer_dichotomy` also ensures that the transfers vary and each singular
assignment has at most half its uniform mass conditional on full rank.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Transfer

variable {C U I J : Type*} [Fintype C] [Fintype U] [Fintype I]

/-- Full blocks are counted with their assignment and exterior word. -/
def fullCells (B : C → U → Matrix I J ℚ) : Finset (C × U) :=
  univ.filter fun p => rowRank (B p.1 p.2) = Fintype.card I

def fullFiber (B : C → U → Matrix I J ℚ) (c : C) : Finset U :=
  univ.filter fun u => rowRank (B c u) = Fintype.card I

def bad (B : C → U → Matrix I J ℚ) (u₀ : U) : Finset U :=
  univ.filter fun u => Fintype.card I < rowRank (joint B u₀ u)

def badPairs (B : C → U → Matrix I J ℚ) : Finset (U × U) :=
  univ.filter fun p => Fintype.card I < rowRank (joint B p.1 p.2)

/-- A change at a designated bit of the component, or any specified update. -/
def changes (B : C → U → Matrix I J ℚ) (σ : C → C) : Finset (C × U) :=
  univ.filter fun p => B p.1 p.2 ≠ B (σ p.1) p.2

variable {B : C → U → Matrix I J ℚ}

omit [Fintype I] in
@[simp] theorem mem_changes {σ : C → C} {p : C × U} :
    p ∈ changes B σ ↔ B p.1 p.2 ≠ B (σ p.1) p.2 := by
  simp [changes]

theorem choose_base (pos : (fullCells B).Nonempty) :
    ∃ c₀ u₀, rowRank (B c₀ u₀) = Fintype.card I ∧
      #(fullCells B) * #(bad B u₀) ≤ Fintype.card C * #(badPairs B) := by
  obtain ⟨p, hp, best⟩ := (fullCells B).exists_min_image (fun q => #(bad B q.2)) pos
  refine ⟨p.1, p.2, (mem_filter.mp hp).2, ?_⟩
  calc
    _ = ∑ _q ∈ fullCells B, #(bad B p.2) := by simp
    _ ≤ ∑ q ∈ fullCells B, #(bad B q.2) := sum_le_sum best
    _ ≤ ∑ q : C × U, #(bad B q.2) := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : C, ∑ u : U, #(bad B u)) = _
      rw [sum_const, card_univ, smul_eq_mul]
      simp only [badPairs, bad, card_filter, Fintype.sum_prod_type]

variable [DecidableEq I] {c₀ : C} {u₀ : U} {D : C → Matrix I I ℚ}

omit [Fintype C] in
theorem Common.good_iff (h : Common B c₀ u₀ D) (u : U) :
    u ∉ bad B u₀ ↔ ∀ c, B c u = D c * B c₀ u := by
  rw [← h.test]
  simp [bad]

/-- A change more frequent than the failures forces two distinct transfers. -/
theorem Common.varies (h : Common B c₀ u₀ D) {σ : C → C}
    (many : Fintype.card C * #(bad B u₀) < #(changes B σ)) :
    ∃ c, D c ≠ D (σ c) := by
  by_contra no
  have same : ∀ c, D c = D (σ c) := fun c => by_contradiction fun ne => no ⟨c, ne⟩
  have sub : changes B σ ⊆ (univ : Finset C) ×ˢ bad B u₀ := by
    rintro ⟨c, u⟩ hu
    refine mem_product.mpr ⟨mem_univ _, ?_⟩
    by_contra good
    have law := (h.good_iff u).mp good
    exact (mem_filter.mp hu).2 ((law c).trans (by rw [same c, ← law]))
  exact not_le_of_gt many (by simpa only [card_product, card_univ] using card_le_card sub)

variable [Fintype J]

omit [Fintype C] in
theorem Common.singular (h : Common B c₀ u₀ D) {c : C} (singular : ¬ IsUnit (D c)) :
    fullFiber B c ⊆ bad B u₀ := by
  intro u hu
  by_contra good
  have full : rowRank (B c u) = Fintype.card I := (mem_filter.mp hu).2
  rw [(h.good_iff u).mp good c, full_mul_iff] at full
  exact singular full.1

/-- The comparison failure rate is smaller than the full-block rate.
There is a common transfer outside a single exceptional set of words. -/
theorem averaged_transfer
    (small : Fintype.card C * #(badPairs B) < #(fullCells B) * Fintype.card U) :
    ∃ c₀ u₀ D, Common B c₀ u₀ D ∧
      #(fullCells B) * #(bad B u₀) ≤ Fintype.card C * #(badPairs B) := by
  have pos : (fullCells B).Nonempty := by
    by_contra empty
    simp [not_nonempty_iff_eq_empty.mp empty] at small
  obtain ⟨c, u, full, bound⟩ := choose_base pos
  have some_pass : ∃ v, rowRank (joint B u v) ≤ Fintype.card I := by
    by_contra none
    apply (card_lt_iff_ne_univ _).mp (Nat.lt_of_mul_lt_mul_left (bound.trans_lt small))
    exact eq_univ_of_forall fun v =>
      mem_filter.mpr ⟨mem_univ v, lt_of_not_ge fun hv => none ⟨v, hv⟩⟩
  obtain ⟨D, law⟩ := common_transfer full some_pass
  exact ⟨c, u, D, law, bound⟩

/-- With comparison failure probability `p`, full probability `f` and change
probability `d`, the two hypotheses are `p < f * d` and `2 * p ≤ f²`.
The last bound compares a singular assignment to half its uniform mass. -/
theorem transfer_dichotomy {σ : C → C}
    (many : Fintype.card C * (Fintype.card C * #(badPairs B)) <
      #(fullCells B) * #(changes B σ))
    (few : 2 * Fintype.card C * (Fintype.card C * #(badPairs B)) ≤
      #(fullCells B) * #(fullCells B)) :
    ∃ c₀ u₀ D, Common B c₀ u₀ D ∧
      #(fullCells B) * #(bad B u₀) ≤ Fintype.card C * #(badPairs B) ∧
      (∃ c, D c ≠ D (σ c)) ∧
      ∀ c, ¬ IsUnit (D c) → 2 * Fintype.card C * #(fullFiber B c) ≤ #(fullCells B) := by
  have small : Fintype.card C * #(badPairs B) < #(fullCells B) * Fintype.card U := by
    apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card C)
    refine many.trans_le ((Nat.mul_le_mul_left _ (card_le_univ _)).trans ?_)
    rw [Fintype.card_prod, mul_left_comm]
  obtain ⟨c₀, u₀, D, law, bound⟩ := averaged_transfer small
  refine ⟨c₀, u₀, D, law, bound, law.varies ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := #(fullCells B))
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ bound).trans_lt many
  · intro c singular
    have pos : 0 < #(fullCells B) :=
      card_pos.mpr ⟨(c₀, u₀), mem_filter.mpr ⟨mem_univ _, law.full⟩⟩
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _
      (card_le_card (law.singular singular))).trans bound)).trans few

end Direct.Section.Transfer
