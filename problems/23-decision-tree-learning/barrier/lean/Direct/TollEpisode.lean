import Direct.TollSteps
import Direct.TollRound

/-! The price bound for the stage that defers one slot. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {q : Fb I}
    {k n : ℕ} {Y Z : Finset I} {a : I → ℕ} {p : I}

/-- Trace before dependence disappears or an AND is exposed. The caller can stop at any time.
Y holds ones, Z the unqueried positions, a the unspent prices. -/
inductive Episode (q : Fb I) (k : ℕ) (p : I) : Finset I → Finset I → (I → ℕ) → ℕ → Prop
  | stop (Y Z a) : Episode q k p Y Z a 0
  | direct {Y Z a i n} (h : Focus q k p Y Z a i)
      (free : a i = 0) (b : Bool)
      (tail : Episode q k p (if b then insert i Y else Y) (Z.erase i) a n) :
      Episode q k p Y Z a (n + if b then 1 else 0)
  | wait {Y Z a i n} (h : Focus q k p Y Z a i)
      (high : 2 ≤ a i) (tail : Episode q k p Y Z (debit a i) n) : Episode q k p Y Z a (n+1)
  | call {Y Z a i n} (h : Focus q k p Y Z a i)
      (last : a i = 1) (b : Bool)
      (tail : Episode q k p (if b then insert i Y else Y) (Z.erase i) (debit a i) n) :
      Episode q k p Y Z a (n+1)

theorem Episode.charges (t : Episode q k p Y Z a n) : Charges (2*k) (reserve q p Y a) n := by
  induction t with
  | stop => exact .done _
  | direct h _ b _ ih =>
    cases b
    · exact ih
    exact .pay (stay_active h.up h.available _) h.direct ih
  | wait h large _ ih =>
    exact .pay (stay_active h.up h.available _) (h.paid (by omega)) ih
  | call h last b _ ih =>
    have drop := h.paid (by omega)
    cases b
    · exact .pay (stay_active h.up h.available _) drop ih
    exact .pay (stay_active h.up h.available _) (drop.next (read_after ..)) ih

theorem Episode.cost (t : Episode q k p Y Z a n) (positive : 0 < k) :
    n ≤ limit k (reserve q p Y a) :=
  t.charges.limit (by omega) (binary_up _)

end Direct.Toll
