import Direct.CrownFees

/-! The estimator only needs the two computed costs, never the unknown minima. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {b : Bool} {S : Finset I} {m n : ℕ}

def chooseCost (l r : ℕ) := if l < r then max (l+1) r else max l (r+1)

theorem paid_max (a : paid f m) (b : paid f n) : paid f (max m n) := by
  cases le_total m n with
  | inl h => rwa [max_eq_right h]
  | inr h => rwa [max_eq_left h]

theorem Split.prediction (h : Split S J Q f) (liveJ : live J) (big : 2 ≤ V f)
    (z : good (Q false) m) (u : good (Q true) n) : paid f (chooseCost m n) := by
  have prod := dominant_product h
  have sum : V (Q false) + V (Q true) ≤ V f := by
    have p := Nat.mul_le_mul_right (V (Q false)+V (Q true)) (V_positive liveJ)
    rw [one_mul] at p
    exact p.trans prod
  by_cases e : V (Q false) ≤ V (Q true)
  · have l := plus_branch big z (fun a => bank_half (by omega) (by omega))
    have r := h.easy liveJ big true u
    exact (paid_max l r).weaker (by unfold chooseCost;split <;> omega)
  have l := h.easy liveJ big false z
  have r := plus_branch big u (fun a => bank_half (by omega) (by omega))
  exact (paid_max l r).weaker (by unfold chooseCost;split <;> omega)

def charge (J : Fb I) (b : Bool) := if box J b then 0 else 1

theorem Split.cheap (h : Split S J Q f) (liveJ : live J) (big : 2 ≤ V f)
    (z : good (Q b) m) : paid f (m + charge J b) := by
  unfold charge
  split
  · exact h.easy liveJ big b z
  rename_i bad
  apply h.unit big _ z
  have p := V_positive liveJ
  have t := V_le_U b J
  have n : U b J ≠ 1 := fun e => bad ((U_iff_box (live_values liveJ b)).mp e)
  omega

theorem Split.nonliteral (h : Split S J Q f) (liveJ : live J)
    (big : 2 ≤ V f) (z : good (Q false) m) (u : good (Q true) n) :
    paid f (max (m + charge J false) (n + charge J true)) :=
  paid_max (h.cheap liveJ big z) (h.cheap liveJ big u)

end Direct.Crown
