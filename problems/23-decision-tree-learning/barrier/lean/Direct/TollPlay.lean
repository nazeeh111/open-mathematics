import Direct.TollLive
import Direct.TollRound

/-! Count all virtual payments on a prefix using the actual decisions and responses. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {q : Fb I}
    {k n : ℕ} {Y Z : Finset I} {a : I → ℕ}

/-- Finite trace viewed at the gate. The caller can stop at any time.
Y holds ones, Z the unqueried positions, a the unspent prices. -/
inductive Play (q : Fb I) (k : ℕ) : Finset I → Finset I → (I → ℕ) → ℕ → Prop
  | stop (Y Z a) : Play q k Y Z a 0
  | direct {Y Z a i n} (h : Choice q k Y Z a i) (low : q (forces Y ∅) = false)
      (free : a i = 0) (b : Bool)
      (tail : Play q k (if b then insert i Y else Y) (Z.erase i) a n) :
      Play q k Y Z a (n + if b then 1 else 0)
  | wait {Y Z a i n} (h : Choice q k Y Z a i) (low : q (forces Y ∅) = false)
      (high : 2 ≤ a i) (tail : Play q k Y Z (debit a i) n) : Play q k Y Z a (n+1)
  | call {Y Z a i n} (h : Choice q k Y Z a i) (low : q (forces Y ∅) = false)
      (last : a i = 1) (b : Bool)
      (tail : Play q k (if b then insert i Y else Y) (Z.erase i) (debit a i) n) :
      Play q k Y Z a (n+1)

theorem Play.charges (t : Play q k Y Z a n) : Charges (2*k) (total q Y a) n := by
  induction t with
  | stop => exact .done _
  | direct h low _ b _ ih =>
    cases b
    · exact ih
    exact .pay (nonzero _ _ low) h.direct ih
  | wait h low large _ ih =>
    exact .pay (nonzero _ _ low) (h.paid (by omega)) ih
  | call h low last b _ ih =>
    have drop := h.paid (by omega)
    cases b
    · exact .pay (nonzero _ _ low) drop ih
    exact .pay (nonzero _ _ low) (drop.next (after_response ..)) ih

theorem Play.cost (t : Play q k Y Z a n) (p : 0 < k) :
    n ≤ limit k (total q Y a) :=
  t.charges.limit (by omega) (binary_up _)

end Direct.Toll
