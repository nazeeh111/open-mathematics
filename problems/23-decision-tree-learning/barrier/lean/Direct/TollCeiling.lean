import Direct.CrownLedger
import Direct.TollRound

/-! An attained parent ceiling and the weight retained by a possible marked child. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f g : Fb I} {u c : ℕ}

/-- c is the largest fee allowed by the parent. Only the proof uses it. -/
structure Ceiling (f : Fb I) (c : ℕ) : Prop where
  fits : paid f c
  next : bank f < 2^(c+7)

theorem some_ceiling (big : 2 ≤ V f) : ∃ c, Ceiling f c := by
  let b := binary (bank f + 1)
  have cap : bank f + 1 ≤ 2^b := binary_up _
  have least := paid_two big
  have p : 8 < b := by
    by_contra bad
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_of_not_gt bad)
    change 2^8 ≤ bank f at least
    omega
  refine ⟨b-7,?_,?_⟩
  · change 2^(b-7+6) ≤ bank f
    by_contra no
    have u : bank f + 1 ≤ 2^(b-7+6) := Nat.lt_of_not_ge no
    have x : b ≤ b-7+6 := binary_le u
    omega
  rw [Nat.sub_add_cancel (by omega : 7 ≤ b)]
  omega

theorem Ceiling.small (h : Ceiling f c) (big : 2 ≤ V f) : 2 ≤ c := by
  by_contra no
  have lower := paid_two big
  change 2^8 ≤ bank f at lower
  have v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show c+7 ≤ 8 by omega)
  have := h.next
  omega

theorem Ceiling.increment (h : Ceiling f c) (big : 2 ≤ V f)
    (p : good g u) (gain : 2 * bank g ≤ bank f) : u < c := by
  rcases p with ⟨_,low⟩|⟨_,low⟩|⟨_,ok⟩
  · have := h.small big; omega
  · have := h.small big; omega
  by_contra no
  have m : 2^(c+7) ≤ 2*bank g := by
    rw [show c+7 = 1+(c+6) by omega,pow_add,pow_one]
    exact Nat.mul_le_mul_left 2
      (le_trans (Nat.pow_le_pow_right (by decide) (by omega : c+6 ≤ u+6)) ok)
  exact (Nat.not_lt.mpr (m.trans gain)) h.next

theorem outstanding (p : good g u) (pos : live g) : 2^(u-1) ≤ V g ^ 9 := by
  have lo := V_positive pos
  by_cases small : u ≤ 1
  · rw [Nat.sub_eq_zero_of_le small,pow_zero]
    exact Nat.one_le_pow _ _ lo
  rcases p with ⟨_,b⟩|⟨_,b⟩|⟨_,ok⟩
  · omega
  · omega
  have le : 2^(u-1) * 2^7 ≤ 4 * V g ^ 9 := by
    rw [← pow_add,show u-1+7 = u+6 by omega]
    exact ok.trans (maximum_bank _ lo)
  omega

end Direct.Toll
