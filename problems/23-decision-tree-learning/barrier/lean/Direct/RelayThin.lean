import Direct.RelayThreshold

/-! Two low positions rule out a significant set under a product reserve. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {w : I → ℕ} {S : Finset I}
  {N V : ℕ} {i j : I}

/-- If every product on at most r-2 slots leaves three exponent
units in reserve, every significant support has at most one low slot. -/
theorem low_pair {r : ℕ} (few : S.card ≤ r)
    (a : i ∈ S) (b : j ∈ S) (ne : i ≠ j) (n : 3 ≤ N)
    (u : w i^N ≤ V) (v : w j^N ≤ V)
    (room : ∀ T ⊆ S, T.card ≤ r-2 → (∏ k ∈ T, w k)^N ≤ V^(N-3)) :
    ¬ substantial N V (∏ k ∈ S, w k) := by
  let T := (S.erase i).erase j
  have sub : T ⊆ S := (erase_subset ..).trans (erase_subset ..)
  have m : j ∈ S.erase i := mem_erase.mpr ⟨ne.symm,b⟩
  have card : T.card ≤ r-2 := by
    unfold T
    rw [card_erase_of_mem m,card_erase_of_mem a]
    omega
  have small := room T sub card
  have eq : (∏ k ∈ S, w k) = w i * (w j * ∏ k ∈ T, w k) := by
    unfold T
    rw [mul_prod_erase _ _ m, mul_prod_erase _ _ a]
  unfold substantial
  apply not_lt_of_ge
  rw [eq,mul_pow,mul_pow]
  exact (Nat.mul_le_mul u (Nat.mul_le_mul v small)).trans_eq (by
    rw [← pow_succ', ← pow_succ',show N-3+1+1=N-1 by omega])

omit [DecidableEq I] in
theorem two_words (h : ∀ i ∈ S, ∀ j ∈ S, w i^N ≤ V → w j^N ≤ V → i = j)
    (x : I → Bool) : ∃ b, ∀ i ∈ S, w i^N ≤ V → x i = b := by
  by_cases some : ∃ i ∈ S, w i^N ≤ V
  · obtain ⟨i,m,a⟩ := some
    exact ⟨x i,fun j u b => congrArg x (h j u i m b a)⟩
  exact ⟨false,fun i m t => (some ⟨i,m,t⟩).elim⟩

end Direct.Relay
