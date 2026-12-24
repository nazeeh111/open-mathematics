import Direct.TollSpend

/-! The most frequent available position pays in either type of step. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {k a b c d w : ℕ}

def falling (d a b : ℕ) : Prop := a + d*b ≤ d*a

theorem falling.next (q : falling d a b) {u : ℕ} (p : u ≤ b) : falling d a u :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left d p) a).trans q

theorem falling.le (q : falling d a b) (p : 0 < d) : b ≤ a :=
  Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans q) p

theorem by_vote (n : a ≤ k*w) (lower : 2*b+w ≤ 2*a) : falling (2*k) a b := by
  have h := Nat.mul_le_mul_left k lower
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc, Nat.mul_comm k 2] at h
  unfold falling
  omega

variable {I : Type} [DecidableEq I] [Fintype I] {q : Fb I}
    {x : I → ℕ} {Y Z : Finset I} {i : I}

structure Choice (q : Fb I) (k : ℕ) (Y Z : Finset I) (x : I → ℕ) (i : I) : Prop where
  up : increasing q
  small : short q k
  active : q (forces Y Z) = true
  eligible : i ∈ Z
  likely : ∀ j ∈ Z, vote (pools q Y) (weight x) j ≤ vote (pools q Y) (weight x) i

theorem Choice.paid (h : Choice q k Y Z x i) (p : 0 < x i) :
    falling (2*k) (total q Y x) (total q Y (debit x i)) :=
  by_vote (at_least Y Z h.up h.small h.active _ _ h.likely) (debit_total q Y p).le

theorem Choice.direct (h : Choice q k Y Z x i) :
    falling (2*k) (total q Y x) (total q (insert i Y) x) := by
  apply by_vote (a := total q Y x) (at_least Y Z h.up h.small h.active _ _ h.likely)
  have := wrong_total q x Y i
  omega

theorem after_response (q : Fb I) (Y : Finset I) (x : I → ℕ) (i : I) :
    total q (insert i Y) x ≤ total q Y x := by
  have := wrong_total q x Y i
  omega

end Direct.Toll
