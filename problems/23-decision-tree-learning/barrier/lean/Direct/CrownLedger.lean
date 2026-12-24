import Direct.CrownMeasure
import Mathlib.Tactic.Ring

/-! An integer form of the logarithmic budget for compiled plans. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f g : Fb I} {n : ℕ}

def bank (f : Fb I) := V f ^ 7 * U false f * U true f

def paid (f : Fb I) (n : ℕ) : Prop := 2^(n+6) ≤ bank f

def good (f : Fb I) (n : ℕ) : Prop :=
  (V f = 0 ∧ n = 0) ∨ (V f = 1 ∧ n ≤ 1) ∨ (2 ≤ V f ∧ paid f n)

theorem minimum_bank (f : Fb I) : V f ^ 9 ≤ bank f := by
  calc
    _ = V f ^ 7 * V f * V f := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (V_le_U false f)) (V_le_U true f)

theorem positive_live (h : 0 < V f) : live f := by
  by_contra no
  obtain ⟨b,e⟩ := flat_of_dead no
  rw [e,V_flat] at h
  omega

theorem maximum_bank (f : Fb I) (p : 0 < V f) : bank f ≤ 4 * V f ^ 9 := by
  have r := positive_live p
  calc
    _ ≤ V f ^ 7 * (2*V f) * (2*V f) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (U_cap false r)) (U_cap true r)
    _ = _ := by ring

theorem paid_two (p : 2 ≤ V f) : paid f 2 := by
  apply le_trans _ (minimum_bank f)
  have t := Nat.pow_le_pow_left p 9
  exact (by decide : (2 : ℕ)^(2+6) ≤ 2^9).trans t

theorem paid.weaker (h : paid f n) {m : ℕ} (e : m ≤ n) : paid f m :=
  le_trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.add_le_add_right e 6)) h

theorem paid.more (h : paid f n) (p : bank f ≤ bank g) : paid g n := le_trans h p

theorem paid.plus (h : paid f n) (p : 2 * bank f ≤ bank g) : paid g (n+1) := by
  unfold paid
  rw [show n+1+6 = n+6+1 by omega,pow_succ,mul_comm]
  exact (Nat.mul_le_mul_left _ h).trans p

theorem budget_power (h : good f n) (a : ℕ) (p : V f ≤ 2^a) : n ≤ max 1 (9*a) := by
  rcases h with ⟨_,rfl⟩|⟨_,q⟩|⟨q,t⟩
  · omega
  · omega
  have le : 2^(n+6) ≤ (2 : ℕ)^(a*9+2) := by
    calc
      _ ≤ 4 * V f ^ 9 := le_trans t (maximum_bank _ (by omega))
      _ ≤ 4 * (2^a)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _)
      _ = _ := by rw [pow_add,pow_mul];ring
  have := (Nat.pow_le_pow_iff_right (by decide : (1 : ℕ) < 2)).mp le
  omega

end Direct.Crown
