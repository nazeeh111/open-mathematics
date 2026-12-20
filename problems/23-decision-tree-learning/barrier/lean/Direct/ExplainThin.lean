import Direct.ExplainFill

/-! Overlap conditions and the unique exceptional projection. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

variable {I E : Type}

/-- Each row is the conjunction fixing B to the corresponding tag. -/
structure Table (I E : Type) where
  B : E → Finset I
  tag : E → Finset I

namespace Table

def holds (U : Table I E) (e : E) (X : Finset I) := matchOn (U.B e) X (U.tag e)

def margin (t : ℕ) := (t + 2) / 3

variable [Fintype E] [DecidableEq I]

structure Thin (U : Table I E) (t : ℕ) : Prop where
  width : ∀ e, (U.B e).card = t
  small : ∀ e j, e ≠ j → 3 * (U.B e ∩ U.B j).card ≤ t
  rare : 4 * Fintype.card E ≤ 2 ^ margin t
  compat : ∀ e j, e ≠ j → ∀ X, U.holds e X → U.holds j X → Disjoint (U.B e) (U.B j)

variable {U : Table I E} {t : ℕ} {S : Finset I}

theorem Thin.at_most_one (h : U.Thin t) (short : S.card < t)
    (e j : E) (a : (U.B e \ S).card < margin t)
    (b : (U.B j \ S).card < margin t) : e = j := by
  by_contra ne
  have hi := h.small e j ne
  have sub : U.B e ∪ U.B j ⊆ S ∪ ((U.B e \ S) ∪ (U.B j \ S)) := by
    intro i hx
    by_cases ins : i ∈ S
    · exact mem_union_left _ ins
    simpa [ins] using hx
  have le := (card_le_card sub).trans (card_union_le _ _)
  have sm := card_union_le (U.B e \ S) (U.B j \ S)
  have eq := card_union_add_card_inter (U.B e) (U.B j)
  rw [h.width,h.width] at eq
  unfold margin at *
  omega

theorem Thin.outside (h : U.Thin t) (short : S.card < t) (e : E) :
    1 ≤ (U.B e \ S).card := by
  have sub : U.B e ⊆ S ∪ (U.B e \ S) := by
    intro i hx
    by_cases ins : i ∈ S <;> simp [ins,hx]
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [h.width] at le
  omega

/-- The number of terms missed by the raw support. -/
def misses (U : Table I E) (S : Finset I) : Finset E :=
  univ.filter fun e => Disjoint (U.B e) S

theorem Thin.misses_le (h : U.Thin t) (S : Finset I) : (U.misses S).card ≤ 2^t := by
  have r := h.rare
  have v : margin t ≤ t := by unfold margin; omega
  exact (card_le_univ _).trans ((show Fintype.card E ≤ 2^margin t by omega).trans
    (Nat.pow_le_pow_right (by decide) v))

end Table

end Direct.Explain
