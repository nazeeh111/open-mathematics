import Direct.ExplainPairs

/-! At most 85 surviving narrow terms after sixteen widths of tests. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Short

theorem eliminate {q t y x : ℕ} (pos : 0 < t)
    (a : q*t ≤ 2*x) (b : x^2 ≤ 16*t*y)
    (c : 256*y ≤ q * (q*t + 256*t)) : q ≤ 85 := by
  by_contra! h
  have lo := Nat.pow_le_pow_left a 2
  have hi := Nat.mul_le_mul_left t c
  have z : 0 < (3*q - 256) * q * t^2 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos pos)
  have zz : 0 < 3*q*(q*t^2) - 256*(q*t^2) := by
    rw [← Nat.sub_mul,← mul_assoc]
    exact z
  have e : 256*(q*t^2) < 3*q*(q*t^2) := by omega
  linarith only [lo,hi,b,e]

variable {I E : Type} [DecidableEq I]

theorem survivors {t : ℕ} (pos : 0 < t)
    (V : Finset E) (P : Finset I) (A : E → Finset I)
    (cut : P.card ≤ 16*t)
    (width : ∀ e ∈ V, (A e).card = t)
    (thin : ∀ e ∈ V, ∀ j ∈ V, e ≠ j → 256 * (A e ∩ A j).card ≤ t)
    (narrow : ∀ e ∈ V, 2 * (A e \ P).card ≤ t) :
    V.card ≤ 85 := by
  have hi := (cs P (deg V A)).trans (Nat.mul_le_mul_right _ cut)
  apply eliminate pos _ hi (degree_upper V P A (fun e he => (width e he).le) thin)
  have lo (e) (he : e ∈ V) : t ≤ 2 * (P ∩ A e).card := by
    have eq := card_sdiff_add_card_inter (A e) P
    rw [width e he,inter_comm] at eq
    have := narrow e he
    omega
  unfold deg
  rw [sum_comm]
  simp_rw [mass]
  rw [mul_sum]
  simpa using sum_le_sum lo

end Short

end Direct.Explain
