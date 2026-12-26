import Direct.TollScale
import Direct.CrownLedger

/-! Pay the rounded costs with the proven bank increase in the noncube case. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f g : Fb I}
    {r n t k : ℕ}

theorem spend_bank (v : 2 ≤ V g) (r2 : 2 ≤ r)
    (lower : V g*2^(r-1) ≤ V f) : 2^r * bank g ≤ bank f := by
  calc
    _ ≤ 2^r * (4 * V g ^ 9) := Nat.mul_le_mul_left _ (maximum_bank _ (by omega))
    _ = (V g)^9 * 2^(r+2) := by rw [pow_add];ring
    _ ≤ V g ^ 9 * 2^((r-1)*9) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
    _ = (V g * 2^(r-1))^9 := by rw [Nat.mul_pow,pow_mul]
    _ ≤ _ := (Nat.pow_le_pow_left lower _).trans (minimum_bank f)

theorem low_side (v : 2 ≤ V f) (t1 : t ≤ 1) (r1 : 0 < r)
    (lower : r = 1 ∨ 2^(r-1) ≤ V f) : paid f (t+r) := by
  by_cases small : r = 1
  · exact (paid_two v).weaker (by omega)
  apply le_trans _ (minimum_bank f)
  have big := Nat.pow_le_pow_left (lower.resolve_left small) 9
  rw [← pow_mul] at big
  apply le_trans _ big
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem head_side (v : 2 ≤ V f) (u : good g n) (p : live g) (r1 : 0 < r)
    (lower : r = 1 ∨ V g*2^(r-1) < V f) (gain : 2*bank g ≤ bank f) :
    paid f (n+r) := by
  have pos := V_positive p
  rcases u with ⟨e,_⟩|⟨e,y⟩|⟨high,fee⟩
  · omega
  · rw [e,one_mul] at lower
    exact low_side v y r1 (lower.imp_right Nat.le_of_lt)
  rcases lower with one|b
  · rw [one]
    exact fee.plus gain
  by_cases small : r = 1
  · rw [small]
    exact fee.plus gain
  have h := spend_bank high (r := r) (by omega) b.le
  apply le_trans _ h
  rw [show n+r+6 = r+(n+6) by omega,pow_add]
  exact Nat.mul_le_mul_left _ fee

theorem scaled (p : 0 < k) (h : t ≤ scale k*r) :
    (t+scale k-1)/scale k ≤ r := by
  apply (Nat.div_le_iff_le_mul (scale_pos p)).mpr
  rw [Nat.mul_comm r]
  omega

end Direct.Toll
