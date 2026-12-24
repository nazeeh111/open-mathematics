import Direct.CrownGap
import Direct.CrownPrices

/-! The budget at a small gate given the two path price inequalities, including the branch with a single large factor. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fb I} {t : ℕ}

theorem spare (l : List (Fb I × ℕ)) (a : 2 ≤ V f)
    (price : 2^t * productV l ≤ 2 * V f) (fit : productV l ≤ V f)
    (fees : feasible l)
    (small : ∀ p, l = [p] → 2 * V p.1 ≤ V f) : paid f (spent l+t+1) := by
  have gap : (l.length = 0 ∧ productV l = 1) ∨
      (l.length = 1 ∧ 2*productV l ≤ V f) ∨ 2 ≤ l.length := by
    cases l with
    | nil => exact Or.inl (by simp [productV])
    | cons p l =>
      cases l with
      | nil => exact Or.inr (Or.inl ⟨rfl,by simpa [productV] using small p rfl⟩)
      | cons => exact Or.inr (Or.inr (by simp))
  exact (price_path a price fit (discount l fees) gap).trans (minimum_bank _)

theorem isolated {J : Fb I} {n : ℕ} {b : Bool} {z : Input I} {S : Finset I}
    (h : Span S J f b z) (liveJ : live J)
    (big : V f < 2 * V J) (price : 2^t * V J ≤ 2 * V f)
    (fee : paid J n) : paid f (n+t) := by
  have cheap : t ≤ 1 := by
    by_contra no
    have le : 2^2 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) (by omega)
    have cut := (Nat.mul_le_mul_right (V J) le).trans price
    norm_num at cut
    omega
  exact (fee.plus (h.gain liveJ)).weaker (by omega)

theorem route_cost (l : List (Fb I × ℕ)) (a : 2 ≤ V f)
    (price : 2^t * productV l ≤ 2 * V f) (fit : productV l ≤ V f)
    (fees : feasible l)
    (mask : ∀ p, l = [p] → V f < 2 * V p.1 → ∃ S b z, Span S p.1 f b z) :
    paid f (spent l+t) := by
  by_cases small : ∀ p, l = [p] → 2 * V p.1 ≤ V f
  · exact (spare l a price fit fees small).weaker (by omega)
  push_neg at small
  obtain ⟨p,rfl,big⟩ := small
  obtain ⟨S,b,z,h⟩ := mask p rfl big
  obtain ⟨e,u⟩ := fees p List.mem_cons_self
  simp only [productV,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one] at price
  simpa [spent] using isolated h (positive_live (by omega)) big price u

end Direct.Crown
