import Direct.RelayProduct
import Direct.RelayThreshold

/-! A bounded family of scales contains an affordable significant candidate. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S D : Finset I}
  {V r q N : ℕ} {w : I → ℕ}

def gap (r : ℕ) := (r+2)^(r+1)

/-- The cut can be chosen from the comparison support alone, before
looking at the actual high-query transcript. -/
theorem candidate (pos : ∀ i, 0 < w i) (n : 1 ≤ N) (p : 1 ≤ q)
    (short : (2^(gap r*q))^N < V)
    (few : S.card ≤ r) (large : V ≤ 2^q * ∏ i ∈ S, w i) :
    ∃ j ≤ r, ∃ J : Finset I,
      let a := cut q r j
      J ⊆ S ∧ J.card ≤ r ∧
      V ≤ 2^(q+r*a) * (∏ i ∈ J, w i) ∧
      substantial N V (∏ i ∈ J, w i) ∧
      (∀ i ∈ S \ J, w i^N ≤ V) ∧
      ∀ D, J ⊆ D → (∏ i ∈ D, w i) ≤ V →
        upper w D (2^((r+2)*a)) = J := by
  obtain ⟨j,h,e⟩ := clean few w q
  rw [next] at e
  let a := cut q r j
  let t := 2^((r+2)*a)
  let J := upper w S t
  have sub : J ⊆ S := filter_subset _ _
  have sep : q+r*a < (r+2)*a := separation rfl p
  have cost : (r+2)*a ≤ gap r*q := below rfl h
  have cover := bill few sub (rest e (show J = upper w S t from rfl)) large
  have small : V ≤ t * ∏ i ∈ J, w i :=
    cover.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) sep.le))
  have cutlow : t^N < V := lt_of_le_of_lt
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) cost) _) short
  refine ⟨j,h,J,sub,(card_le_card sub).trans few,cover,
    substantial_of_short n cutlow small,?_,?_⟩
  · intro i m
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    have lo : w i ≤ t := le_of_not_gt (fun g => v (mem_filter.mpr ⟨u,g⟩))
    exact (Nat.pow_le_pow_left lo _).trans cutlow.le
  intro D inc cap
  exact single_set pos small inc cap fun _ m => (mem_filter.mp m).2

end Direct.Relay
