import Direct.RelayTicket

/-! A surviving large profile forces a giant and deletion lowers the ceiling. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S G H R : Finset I}
  {w : I → ℕ} {V q : ℕ} {i : I}

/-- A large section not containing two upper positions has a giant. -/
theorem has_giant (few : S.card ≤ 3) (early : 2^(8*q) < V)
    (large : V ≤ 2^q * ∏ j ∈ S, w j)
    (thin : (upper w S (2^q)).card ≤ 1) :
    ∃ i ∈ S, V ≤ 2^(3*q)*w i := by
  obtain ⟨sub,b⟩ := one_cut few large rfl
  by_cases h : upper w S (2^q) = ∅
  · rw [h,card_empty,prod_empty,mul_one] at b
    have a : (3-0+1)*q ≤ 8*q := by omega
    exact ((Nat.not_lt_of_le (b.trans (Nat.pow_le_pow_right (by decide) a))) early).elim
  have c : (upper w S (2^q)).card = 1 := by
    have p := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    omega
  obtain ⟨i,e⟩ := card_eq_one.mp c
  rw [c,e,prod_singleton] at b
  exact ⟨i,sub (by rw [e];simp),b⟩

/-- The price ceiling for the entire post-deletion support, even
with the formerly assigned light positions restored. -/
theorem deleted (pos : ∀ j, 0 < w j) (early : 2^(8*q) < V)
    (cap : (∏ j ∈ S, w j) ≤ V)
    (giant : ∀ j ∈ G, V ≤ 2^(3*q)*w j)
    (hit : V ≤ 2^q * ∏ j ∈ S, w j → ∃ j ∈ S, j ∈ G)
    (smaller : R ⊆ S \ G) :
    2^q * (∏ j ∈ R, w j) < V := by
  have inc : R ⊆ S := smaller.trans sdiff_subset
  by_cases h : V ≤ 2^q * ∏ j ∈ S, w j
  · obtain ⟨j,a,b⟩ := hit h
    have e : R ⊆ S.erase j := by
      intro k m
      refine mem_erase.mpr ⟨?_,inc m⟩
      rintro rfl
      exact (mem_sdiff.mp (smaller m)).2 b
    have cost := prod_le_prod_of_subset_of_one_le' (f := w) e (fun k _ _ => pos k)
    have pay : (∏ k ∈ R, w k) ≤ 2^(3*q) := by
      apply Nat.le_of_mul_le_mul_left _ (pos j)
      apply le_trans (Nat.mul_le_mul_left _ cost)
      rw [mul_prod_erase _ _ a,mul_comm (w j)]
      exact cap.trans (giant j b)
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ pay) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show q+3*q ≤ 8*q by omega)).trans_lt early
  exact (Nat.mul_le_mul_left _ (prod_le_prod_of_subset_of_one_le' inc
    (fun k _ _ => pos k))).trans_lt (lt_of_not_ge h)

end Direct.Relay
