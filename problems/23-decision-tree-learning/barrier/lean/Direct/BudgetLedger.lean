import Direct.BudgetTree

/-! How local rank estimates pay for every grouping at AND and OR gates. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

/-- The numerical lower estimate is assembled at a non-list node. -/
def lower (short fee descendant heavy mixed : ℕ) :=
  max 2 (max short (max (1 + (fee+9)/7)
    (max descendant (heavy + max 1 mixed))))

theorem lower_sound {short fee descendant heavy mixed r : ℕ}
    (nr : 2 ≤ r) (s : short ≤ r) (k : fee + 3 ≤ 7*(r-1))
    (sub : descendant ≤ r) (a : heavy+1 ≤ r) (b : heavy+mixed ≤ r) :
    lower short fee descendant heavy mixed ≤ r := by
  unfold lower
  omega

theorem price_floor (short fee descendant heavy mixed : ℕ) :
    fee+3 ≤ 7*(lower short fee descendant heavy mixed-1) := by
  unfold lower
  omega

/-- Pay for an arbitrary union at a complete node, distinguishing
zero, one and at least two non-pure light children. -/
theorem aggregation {t p W K : ℕ}
    (fees : K + 3*p ≤ 7*W)
    (heavy : p = 0 → W = 0)
    (short fee descendant : ℕ) :
    1+K+t ≤ 7*(lower short fee descendant W t-1) := by
  unfold lower
  omega

variable {I : Type} (P : Finset I) (K E : I → ℕ)

theorem add_charges (h : ∀ i ∈ P, K i+3 ≤ 7*(E i-1)) :
    (∑ i ∈ P, K i) + 3*P.card ≤ 7*(∑ i ∈ P, (E i-1)) := by
  have le := Finset.sum_le_sum h
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, mul_comm P.card 3] at le
  exact le

theorem pay_union {t : ℕ} (h : ∀ i ∈ P, K i+3 ≤ 7*(E i-1))
    (short fee descendant : ℕ) :
    1 + (∑ i ∈ P, K i) + t ≤
        7*(lower short fee descendant (∑ i ∈ P, (E i-1)) t-1) := by
  apply aggregation (p := P.card) (add_charges P K E h)
  intro empty
  rw [Finset.card_eq_zero.mp empty, sum_empty]

theorem roll_up {d r u : ℕ} (r2 : 2 ≤ r) (sub : d ≤ r)
    (a : d ≤ 1 → u ≤ 1) (b : 2 ≤ d → u ≤ 7*(d-1)) :
    u ≤ 7*(r-1) := by
  omega

theorem count_fits {α L : ℕ} (g : α ≤ 7*(L-1) ∨ α ≤ 1) :
    (if α ≤ 1 then 0 else α) ≤ 7*(L-1) := by
  split <;> omega

end Direct.Budget
