import Direct.ExplainPadding

/-! A simultaneous intersection bound against all earlier rows. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Padding

variable {I E C : Type} [DecidableEq I] [Fintype C] [Nonempty C]

/-- Charge all old rows at once. Taking the alphabet size 16 and
h equal to the ceiling of t/4 gives the parameters in the paper. -/
theorem separated (Y : Finset E) (old : E → I → Option C) (S : Finset I)
    (h : ℕ) (bound : (Fintype.card C + 1)^S.card * Y.card <
      (Fintype.card C)^S.card * 2^h) :
    ∃ f : I → C, ∀ e ∈ Y,
      (S.filter (fun i => old e i = some (f i))).card < h := by
  obtain ⟨f,key⟩ := choose Y old S
  refine ⟨f,fun e he => ?_⟩
  by_contra! ge
  have large : 2^h ≤ cost Y old S f := by
    unfold cost
    exact (Nat.pow_le_pow_right (by decide) ge).trans
      (single_le_sum (f := fun j => (2:ℕ)^
        (S.filter (fun i => old j i = some (f i))).card)
        (fun _ _ => Nat.zero_le _) he)
  exact (not_le_of_gt (key.trans_lt bound)) (Nat.mul_le_mul_left _ large)

end Padding

end Direct.Explain
