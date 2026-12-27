import Monotone.Hits
import Mathlib.Tactic.Ring

/-! The two predicate maxima and the integer score estimates.
All scores in the gap experiments are in units of 1/(9L). -/
namespace CubeTree.Margin
open Finset

variable {I C : Type} [DecidableEq I]

theorem alternate (EA EB : C → Finset I) (U : Finset I)
    (a b : ℕ) (ca : ∀ c, (EA c).card ≤ a) (cb : ∀ c, (EB c).card ≤ b)
    (outcome : (Hits.Covers U EA ∧ 0 < a) ∨ (Hits.Covers U EB ∧ 0 < b)) :
    ∃ i j : ℕ, i+j < a+b ∧ (∀ c, (EA c \ U).card ≤ i) ∧
      (∀ c, (EB c \ U).card ≤ j) := by
  rcases outcome with ⟨hit,pos⟩|⟨hit,pos⟩
  · refine ⟨a-1,b,by omega,?_,fun c => (card_le_card sdiff_subset).trans (cb c)⟩
    exact Hits.reduce (E := EA) (fun c => (ca c).trans (by omega)) hit
  · refine ⟨a,b-1,by omega,fun c => (card_le_card sdiff_subset).trans (ca c),?_⟩
    exact Hits.reduce (E := EB) (fun c => (cb c).trans (by omega)) hit

theorem candidate {d t p q h r : ℕ}
    (tight : h ≤ d+q) (lost : d ≤ t+r*q) (contained : t ≤ p) :
    h ≤ p+(r+1)*q := by
  rw [Nat.add_mul,one_mul]
  omega

/-- A call omitted to prevent an overflow cannot lie on a
forcing run of a compatible tight section. -/
theorem overshoot {x y p g q : ℕ}
    (paid : x+y+p ≤ g+1) (over : q+1 < x+y) :
    p+q < g := by omega

/-- A previously abandoned stage leaves enough distinct raw reads.
The previous stages have total positive budget Cq. -/
theorem abandon {a c d r q : ℕ} (end_count : 8*c*q < a+d)
    (whole : d ≤ c*q) (raw : a ≤ r) :
    2*c*q ≤ r := by
  rw [Nat.mul_assoc] at end_count ⊢
  omega

theorem replay {e f r t : ℕ} (extra : f ≤ e+1) (paid : r ≤ t) :
    4*f - t ≤ (4*e - r) + 4 := by omega

theorem scale {a c q v u : ℕ} (stage : a ≤ 2*c*q)
    (gap : q+2*u ≤ 2*v) :
    a + 4*c*u ≤ 4*c*v := by
  calc
    _ ≤ 2*c*q + 4*c*u := Nat.add_le_add_right stage _
    _ = 2*c*(q+2*u) := by ring
    _ ≤ 2*c*(2*v) := Nat.mul_le_mul_left _ gap
    _ = _ := by ring

theorem slot_price {k L child : ℕ}
    (fee : 2^(k+6*L) ≤ (4*child^9)^L) :
    2^(k+4*L) ≤ child^(9*L) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^L from Nat.pow_pos (by decide))
  rw [pow_mul child 9 L, ← mul_pow]
  refine le_trans ?_ fee
  rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

end CubeTree.Margin
