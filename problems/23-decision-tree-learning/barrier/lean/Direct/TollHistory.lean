import Direct.TollControl
import Direct.TollFirst
import Direct.TollPlay
import Direct.TollEpisode
import Direct.CrownGap

/-! From actual price traces and exposed restrictions to a normalized fee. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] {g : J → Fb I} {q : Fb J} {S : J → Finset I}
    {h : L → Fb I} {r : Fb L} {T : L → Finset I} {f G : Fb I} {p : J}
    {a : J → ℕ} {b : L → ℕ} {k u n m : ℕ}

theorem plain (origin : Frame S g q f k) (qon : live q)
    (full : 2 ≤ V f) (charges : ∀ i, 2^(a i) ≤ U false (g i)^9)
    (trace : Play q k ∅ univ a n) :
    n ≤ allot k * rounds k (total q ∅ a) ∧ paid f (rounds k (total q ∅ a)) := by
  have pos := origin.small.pos qon
  have bill := origin.blocks.initial origin.on origin.risen origin.law origin.up qon
    origin.small charges
  exact ⟨(trace.cost pos).trans (rounds_up pos),direct_bound full pos bill⟩

theorem retained (origin : Frame S g q f k) (qon : live q)
    (full : 2 ≤ V f) (off : a p = 0)
    (prices : ∀ i, i ≠ p → 2^(a i) ≤ U false (g i)^9)
    (first : Episode q k p ∅ (univ.erase p) a n)
    (side : Frame T h r G k) (charges : ∀ j, 2^(b j) ≤ U false (h j)^9)
    (rest : Play r k ∅ univ b m)
    {A : Finset I} {x y : Input I} {c : Bool}
    (meet : Split (S p) (g p) (meetSides G) (slice f A y))
    (gap : Span (S p) (g p) f c x) (fee : good (g p) u) :
    paid f (u + billed k (n+m)) := by
  have kpos := origin.small.pos qon
  exact with_head full kpos (origin.on p) fee (gap.gain (origin.on p))
    (origin.preferred p off prices) (side_term (side.ninth charges) (on_and meet))
    (first.cost kpos) (rest.cost kpos)

theorem released (origin : Frame S g q f k) (qon : live q)
    (full : 2 ≤ V f) (off : a p = 0)
    (prices : ∀ i, i ≠ p → 2^(a i) ≤ U false (g i)^9)
    (first : Episode q k p ∅ (univ.erase p) a n)
    (side : Frame T h r G k) (charges : ∀ j, 2^(b j) ≤ U false (h j)^9)
    (rest : Play r k ∅ univ b m)
    {A : Finset I} {y : Input I} (fix : slice f A y = G) :
    paid f (billed k (n+m)) := by
  have kpos := origin.small.pos qon
  have pos := Nat.pow_le_pow_left (V_positive (origin.on p)) 9
  rw [one_pow] at pos
  have x := (Nat.le_mul_of_pos_right _ pos).trans (origin.preferred p off prices)
  have sz : V G ≤ V f := by rw [← fix]; exact V_slice _ _ _
  have yy := (side.ninth charges).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ sz) 9)
  exact without_head full kpos x yy (first.cost kpos) (rest.cost kpos)

end Direct.Toll
