import Direct.AnchorTouch

/-! Deterministic shrinkage at zero replies and a stopping criterion. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Field K]

theorem monotone (p : Map I K) (Y : Finset I) (H : Finset (Finset I)) (i : I) :
    (advance p Y H i).card ≤ H.card :=
  (shrink _ _ _ _).trans (card_filter_le _ _)

theorem on_zero (p : Map I K) {Y : Finset I} {H : Finset (Finset I)}
    {i : I} {d : ℕ} (out : i ∉ Y) (hit : H.card ≤ d * freq H i) :
    d * (advance p Y H i).card ≤ (d-1) * H.card := by
  have z : (allowed H Y i).card + freq H i = H.card := by
    unfold allowed freq
    simpa [out,add_comm] using
      filter_card_add_filter_neg_card_eq_card (s := H) (fun U => i ∈ U)
  have cost := Nat.mul_le_mul_left d (shrink p Y H i)
  have e := congrArg (fun n => d*n) z
  dsimp only at e
  rw [mul_add] at e
  rw [Nat.sub_mul,one_mul]
  omega

/-- The number of zero replies certifies how many terms can remain. -/
theorem step_cost (p : Map I K) {d m z : ℕ} {i : I} {Y : Finset I} {H : Finset (Finset I)}
    (hit : H.card ≤ d * freq H i) (old : d^z * H.card ≤ (d-1)^z * m) :
    d^(if i ∈ Y then z else z+1) * (advance p Y H i).card ≤
    (d-1)^(if i ∈ Y then z else z+1) * m := by
  by_cases h : i ∈ Y
  · simpa [h] using (Nat.mul_le_mul_left (d^z) (monotone p Y H i)).trans old
  rw [if_neg h,pow_succ,pow_succ,mul_assoc]
  apply (Nat.mul_le_mul_left _ (on_zero p h hit)).trans
  calc
    _ = (d-1)*(d^z * H.card) := by ring
    _ ≤ (d-1)*((d-1)^z * m) := Nat.mul_le_mul_left _ old
    _ = _ := by ring

omit [DecidableEq I] in
theorem exhausted {d m z : ℕ} {H : Finset (Finset I)}
    (bound : d^z * H.card ≤ (d-1)^z * m) (cap : (d-1)^z * m < d^z) :
    H = ∅ := by
  by_contra! miss
  have pos : 1 ≤ H.card := card_pos.mpr (nonempty_iff_ne_empty.mpr miss)
  exact (not_le.mpr cap) (le_trans (by simpa using Nat.mul_le_mul_left (d^z) pos) bound)

end Direct.Anchor
