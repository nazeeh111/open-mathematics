import Direct.RelayThin

/-! In a triple with no price above the square root, two constant words suffice. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {w : I → ℕ} {S : Finset I} {V : ℕ}

theorem singleton_room (large : 1 ≤ V)
    (bounded : ∀ i ∈ S, w i^2 ≤ V)
    (T : Finset I) (sub : T ⊆ S) (few : T.card ≤ 3-2) :
    (∏ i ∈ T, w i)^6 ≤ V^(6-3) := by
  by_cases e : T = ∅
  · subst T
    rw [prod_empty,one_pow]
    exact Nat.one_le_pow _ _ large
  have one : T.card = 1 := by have h := card_pos.mpr (nonempty_iff_ne_empty.mpr e); omega
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  subst T
  have q := bounded i (sub (mem_singleton_self _))
  rw [prod_singleton,show (6:ℕ) = 2*3 by decide,pow_mul]
  exact Nat.pow_le_pow_left q 3

theorem triple (large : 1 ≤ V) (few : S.card ≤ 3)
    (bounded : ∀ i ∈ S, w i^2 ≤ V)
    (h : substantial 6 V (∏ i ∈ S, w i)) (x : I → Bool) :
    ∃ b, ∀ i ∈ S, w i^6 ≤ V → x i = b := by
  apply two_words _ x
  intro i a j b l m
  by_contra ne
  exact low_pair few a b ne (by decide) l m (singleton_room large bounded) h

end Direct.Relay
