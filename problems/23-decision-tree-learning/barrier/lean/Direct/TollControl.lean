import Direct.TollReserve
import Direct.TollTotal

/-! Combine the prefix and continuation charges, including requests at an AND exit. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {f g R : Fb I} {k u n m a b : ℕ}

def billed (k n : ℕ) := (n + scale k - 1) / scale k

theorem without_head (large : 2 ≤ V f) (positive : 0 < k)
    (x : a ≤ (2*k*V f)^9) (y : b ≤ (2*k*V f)^9)
    (p : n ≤ limit k a) (q : m ≤ limit k b) :
    paid f (billed k (n+m)) := by
  obtain ⟨r,rp,cap,bound⟩ := relative 1 (V f) (by decide)
  have pay := combined (a := a) (b := b) (k := k) (by decide : 0 < 1) rp cap
    (by simpa using x) (by simpa using y)
  have cost := scaled positive ((Nat.add_le_add p q).trans pay)
  rw [one_mul] at bound
  exact (low_side large (by decide : 0 ≤ 1) rp
    (bound.imp_right Nat.le_of_lt)).weaker (by simpa [billed] using cost)

theorem with_head (large : 2 ≤ V f) (positive : 0 < k)
    (liveH : live g) (fee : good g u) (gain : 2*bank g ≤ bank f)
    (x : a*V g^9 ≤ (2*k*V f)^9) (y : b*V g^9 ≤ (2*k*V f)^9)
    (p : n ≤ limit k a) (q : m ≤ limit k b) :
    paid f (u+billed k (n+m)) := by
  have pos := V_positive liveH
  obtain ⟨r,rp,cap,bound⟩ := relative (V g) (V f) pos
  have pay := combined pos rp cap x y
  have cost := scaled positive ((Nat.add_le_add p q).trans pay)
  exact (head_side large fee liveH rp bound gain).weaker (Nat.add_le_add_left cost u)

theorem side_term (side : b ≤ (2*k*V R)^9) (rel : V g*V R ≤ V f) :
    b*V g^9 ≤ (2*k*V f)^9 := by
  apply le_trans (Nat.mul_le_mul_right _ side)
  rw [← Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm (V R)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ rel) _

theorem on_and {A T : Finset I} {y : Input I}
    (branch : Split A g (meetSides R) (slice f T y)) :
    V g * V R ≤ V f := by
  have t := (dominant_product branch).trans (V_slice T y f)
  simpa [meetSides,V_flat] using t

theorem direct_bound (large : 2 ≤ V f) (pk : 0 < k)
    (x : a ≤ k*V f*(2*V f)^9) : paid f (rounds k a) := by
  have lim := rounds_le pk large x
  have h : 2^((binary (V f))+6) ≤ bank f := by
    apply le_trans _ (minimum_bank f)
    have b := binary_limit large
    have t : 128 ≤ V f ^ 8 :=
      (by decide : (128:ℕ) ≤ 2^8).trans (Nat.pow_le_pow_left large 8)
    calc
      _ ≤ 2 * V f * 2^6 := by rw [pow_add]; exact Nat.mul_le_mul_right _ b
      _ = 128 * V f := by ring
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ t
  exact paid.weaker h lim

end Direct.Toll
