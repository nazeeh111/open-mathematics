import Equality
import Consequence

/-! The exact integer penalty on unordered row pairs.
The final application keeps both cut estimates as explicit hypotheses. -/
namespace Balance.Layout
open Finset
variable {N : ℕ} (P : Layout N)

def level (i j : Fin N) : ℤ := (P.D i j - low N) / 2
def excessHi : ℤ := ∑ i, ∑ j, if i < j then max (P.level i j - 1) 0 else 0
def excessLo : ℤ := ∑ i, ∑ j, if i < j then 2 * max (-P.level i j) 0 else 0

private lemma pair_slack (hn : N % 3 = 1) (i j : Fin N) :
    slack (P.centered i j) =
      12 * (max (P.level i j - 1) 0 + 2 * max (-P.level i j) 0) := by
  obtain ⟨h, k, hk⟩ := low_arith hn
  obtain ⟨q, hq⟩ := P.even_distance i j
  unfold level slack centered
  rw [abs_eq_max_neg]
  omega

/-- Exact excess identity, using P.triple = 3 I. -/
theorem exact_excess (hn : N % 3 = 1) :
    3 * P.triple = 4*(N : ℤ)*(N-1) + 12*(P.excessHi + P.excessLo) := by
  let f := fun i j : Fin N => if i < j then slack (P.centered i j) else 0
  have split (i j : Fin N) :
      (if j = i then 0 else slack (P.centered i j)) = f i j + f j i := by
    have hs : P.centered j i = P.centered i j := by
      unfold centered
      rw [P.symmetric j i]
    rcases lt_trichotomy i j with h|h|h
    · simp [f, h, not_lt.mpr h.le, h.ne']
    · subst j; simp [f]
    · simp [f, h, not_lt.mpr h.le, h.ne, hs]
  have hs : P.totalSlack = 2 * ∑ i, ∑ j, f i j := by
    unfold totalSlack
    simp_rw [split, sum_add_distrib]
    rw [sum_comm (f := fun i j => f j i), two_mul]
  have hp : (∑ i, ∑ j, f i j) = 12*(P.excessHi + P.excessLo) := by
    unfold excessHi excessLo
    simp only [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simpa [f, h] using P.pair_slack hn i j
    · simp [f, h]
  rw [P.slack_identity, hp] at hs
  linarith

end Balance.Layout

namespace Balance.Order88
open Finset

/-- Apply the arithmetic checks to the distances of an actual Latin square. -/
theorem conditional_bound {L : Fin 88 → Fin 88 → Fin 88} (lat : IsLatin L)
    (b : ℤ) (h : 0 ≤ b) (l : b ≤ 43)
    (lo : let X := (layoutOf lat).excessHi
          let Y := (layoutOf lat).excessLo
          X+Y ≤ 4047 → b ≤ 18 → lower b ≤ 87*(85*Y+60*X))
    (hi : let X := (layoutOf lat).excessHi
          let Y := (layoutOf lat).excessLo
          X+Y ≤ 4047 → 17 ≤ b → 0 < E b - 87*(85*X+b*Y) →
          6*88*(E b - 87*(85*X+b*Y))^2 ≤ W b * (V b + 6*87*88*Y)) :
    8800 ≤ (layoutOf lat).imbalance := by
  let P := layoutOf lat
  have hx : 0 ≤ P.excessHi := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split <;> omega
  have hy : 0 ≤ P.excessLo := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split <;> omega
  have pen := penalty b _ _ h l hy lo hi hx
  have eq := P.exact_excess (by decide)
  norm_num at eq
  have fin := final_value _ _ P.triple pen (by linarith)
  have q : (3:ℚ)*8800 ≤ (P.triple : ℚ) := by exact_mod_cast fin
  change (8800:ℚ) ≤ (P.triple : ℚ) / 3
  linarith

end Balance.Order88
