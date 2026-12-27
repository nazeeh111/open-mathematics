import Direct.RelayOneCut
import Direct.RelayThreshold

/-! At most r upper inputs and a passing nonempty candidate at a single cutoff. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S D : Finset I}
  {V r q N : ℕ} {w : I → ℕ}

theorem enough (pos : ∀ i, 0 < w i) (few : S.card ≤ r)
    (large : V ≤ 2^q * ∏ i ∈ S, w i) (cap : (∏ i ∈ D, w i) ≤ V)
    (used : upper w S (2^q) ⊆ D) :
    (upper w D (2^q)).card ≤ r := by
  let J := upper w S (2^q)
  have sub : J ⊆ upper w D (2^q) :=
    fun _ p => mem_filter.mpr ⟨used p,(mem_filter.mp p).2⟩
  have bill := one_cut few large (show J = upper w S (2^q) from rfl)
  have h := cap_outside pos bill.2 used cap
  have size := (card_le_card bill.1).trans few
  have k := card_sdiff_add_card_eq_card sub
  omega

theorem passes (n : 1 ≤ N) (few : S.card ≤ r)
    (early : (2^((r+1)*q))^N < V)
    (large : V ≤ 2^q * ∏ i ∈ S, w i) :
    let J := upper w S (2^q)
    J.Nonempty ∧ V ≤ 2^((r+1)*q) * (∏ i ∈ J, w i) ∧
      substantial N V (∏ i ∈ J, w i) := by
  let J := upper w S (2^q)
  have a := one_cut few large (show J = upper w S (2^q) from rfl)
  have b : V ≤ 2^((r+1)*q) * (∏ i ∈ J, w i) := a.2.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega))))
  refine ⟨?_,b,substantial_of_short n early b⟩
  by_contra h
  have e : J = ∅ := not_nonempty_iff_eq_empty.mp h
  rw [e,prod_empty,mul_one] at b
  have m : 2^((r+1)*q) ≤ (2^((r+1)*q))^N := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 0 < (2:ℕ)^((r+1)*q) by positivity) n
  exact (Nat.not_lt_of_le (b.trans m)) early

end Direct.Relay
