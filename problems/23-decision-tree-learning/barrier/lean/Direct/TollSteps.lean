import Direct.TollFocus

/-! Both price updates decrease the selected part of the certificate weight. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {q : Fb I} {k : ℕ}
    {p i : I} {Y Z : Finset I} {a : I → ℕ}

theorem drop_entry (q : Fb I) (p : I) (Y : Finset I) (h : 0 < a i) :
    2 * reserve q p Y (debit a i) + vote (stratum q p Y) (weight a) i = 2 * reserve q p Y a := by
  unfold reserve vote
  rw [mul_sum,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun N _ => credit_halves h N

theorem drop_answer (q : Fb I) (p : I) (a : I → ℕ) (Y : Finset I) (i : I) :
    reserve q p (insert i Y) a + vote (stratum q p Y) (weight a) i = reserve q p Y a := by
  have e : stratum q p (insert i Y) = (stratum q p Y).filter (fun N => i ∉ N) := by
    unfold stratum
    rw [pools_insert]
    ext A
    simp [and_assoc,and_left_comm,and_comm]
  unfold reserve vote
  rw [e,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun N _ => ?_
  by_cases h : i ∈ N <;> simp [h]

theorem Focus.paid (h : Focus q k p Y Z a i) (price : 0 < a i) :
    falling (2*k) (reserve q p Y a) (reserve q p Y (debit a i)) :=
  by_vote h.amount (drop_entry q p Y price).le

theorem Focus.direct (h : Focus q k p Y Z a i) :
    falling (2*k) (reserve q p Y a) (reserve q p (insert i Y) a) := by
  apply by_vote h.amount
  have := drop_answer q p a Y i
  omega

theorem read_after (q : Fb I) (p : I) (Y : Finset I) (a : I → ℕ) (i : I) :
    reserve q p (insert i Y) a ≤ reserve q p Y a := by
  have := drop_answer q p a Y i
  omega

end Direct.Toll
