import Direct.ExplainThin

/-! Forcing all terms to be false by pinning only outside coordinates. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Table

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {U : Table I E}
variable {t : ℕ} {S : Finset I}

/-- The assignments that have yet to rule out the displayed term. -/
def openSet (U : Table I E) (S : Finset I) (e : E) :=
  univ.filter fun X => matchOn (U.B e \ S) X (U.tag e)

/-- No completion on S can meet even one of the terms. -/
def clear (U : Table I E) (S : Finset I) :=
  univ \ univ.biUnion (U.openSet S)

theorem mem_clear {X : Finset I} :
    X ∈ U.clear S ↔ ∀ e, ¬matchOn (U.B e \ S) X (U.tag e) := by
  simp [clear,openSet]

omit [Fintype E] in
theorem openSet_le (e : E) (d : ℕ) (wide : d ≤ (U.B e \ S).card) :
    (U.openSet S e).card * 2^d ≤ size I :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) wide)).trans
    (pinned _ _ (U.tag e) fun _ hx => (mem_filter.mp hx).2)

/-- Bound the union in two groups. Use the sharper single-event
bound for the unique term with few unpinned positions, if present. -/
theorem Thin.clear_bound (h : U.Thin t) (short : S.card < t) :
    size I ≤ 4 * (U.clear S).card := by
  let A := (univ : Finset E).filter (fun e => (U.B e \ S).card < margin t)
  let B := (univ : Finset E) \ A
  have one : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he j hj
    exact h.at_most_one short e j (mem_filter.mp he).2 (mem_filter.mp hj).2
  have few : 2 * (A.biUnion (U.openSet S)).card ≤ size I := by
    rw [mul_comm]
    apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
    rw [sum_mul]
    have sm : ∀ e ∈ A, (U.openSet S e).card * 2 ≤ size I := by
      intro e _
      simpa only [pow_one] using openSet_le e 1 (h.outside short e)
    exact (sum_le_card_nsmul _ _ _ sm).trans (by simpa using Nat.mul_le_mul_right (size I) one)
  have many : 4 * (B.biUnion (U.openSet S)).card ≤ size I := by
    have bound : (B.biUnion (U.openSet S)).card * 2^margin t ≤ B.card * size I := by
      apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
      rw [sum_mul]
      apply le_trans (sum_le_card_nsmul B _ (size I) ?_) (le_of_eq (by simp))
      intro e he
      apply openSet_le
      exact le_of_not_gt (fun near => (mem_sdiff.mp he).2
        (mem_filter.mpr ⟨mem_univ _,near⟩))
    have small := (Nat.mul_le_mul_left 4 (card_le_univ B)).trans h.rare
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := margin t))
    rw [mul_assoc]
    calc
      _ ≤ 4 * (B.card * size I) := Nat.mul_le_mul_left _ bound
      _ = 4 * B.card * size I := (mul_assoc _ _ _).symm
      _ ≤ 2^margin t * size I := Nat.mul_le_mul_right _ small
      _ = _ := mul_comm _ _
  let V := univ.biUnion (U.openSet S)
  have split : V ⊆ A.biUnion (U.openSet S) ∪ B.biUnion (U.openSet S) := by
    intro X hx
    obtain ⟨e,he,inX⟩ := mem_biUnion.mp hx
    by_cases ha : e ∈ A
    · exact mem_union_left _ (mem_biUnion.mpr ⟨e,ha,inX⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨he,ha⟩,inX⟩)
  have cap := (card_le_card split).trans (card_union_le _ _)
  have eq : (U.clear S).card + V.card = size I :=
    (card_sdiff_add_card_eq_card (subset_univ V)).trans card_univ
  omega

end Table

end Direct.Explain
