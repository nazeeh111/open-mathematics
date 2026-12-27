import Direct.PilotCounter
import Direct.PilotPay

/-! From a paid continuation of a simulation to the total control cost. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

namespace Test

variable {X I : Type} [DecidableEq X] [DecidableEq I] {C K : X → Bool}
    {x : I → X → Bool} {t : Test X} {A : Finset I} {i l : I} {S : Finset X}
    {V W b d : ℕ} {price : X → ℕ} {f : I → ℕ}

/-- Prices equal one on controls and on all light data questions. -/
def safe (t : Test X) (C : X → Bool) (price : X → ℕ) (V : ℕ) : Prop :=
  ∀ z, 2^(t.toll C z) * (∏ j ∈ t.seen z, price j) ≤ 2*V

omit [DecidableEq I] in
theorem clock (e : t.earns C K (x l) S)
    (ok : t.safe C price V) (pos : ∀ j, 1 ≤ price j)
    (cost : W = ∏ j ∈ S, price j)
    (limit : 2*V < 2^(d+1)*W) :
    t.paid C K (x l) ≤ d := by
  obtain ⟨z,_,h,a⟩ := e
  have q : W ≤ ∏ j ∈ t.seen z, price j := by
    rw [cost]
    exact prod_le_prod_of_subset_of_one_le' h (fun j _ _ => pos j)
  by_contra! no
  apply (Nat.not_le_of_lt limit)
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (no.trans_le a)) q).trans (ok z)

theorem phase (e : t.earns C K (x l) S) (u : l ∈ A)
    (ok : t.safe C price V) (pos : ∀ j, 1 ≤ price j)
    (cost : W = ∏ j ∈ S, price j) (limit : 2*V < 2^(d+1)*W)
    (loss : ∀ j ∈ A, f j ≤ t.paid C K (x j)) (bnd : balanced A f)
    (a : i ∈ A) (cheap : ∀ j ∈ A, f i ≤ f j) (one : b ≤ 1) :
    (∑ j ∈ A, f j) + b ≤ A.card*(d+1) :=
  closing u ((loss l u).trans (clock e ok pos cost limit)) bnd a cheap one

end Test

end Direct.Pilot
