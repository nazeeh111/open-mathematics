import Estimates
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Adam.Dense
open Finset

/-- With too few pivot ranks to cover the inner chain cuts there is a cut
at distance at least d from every pivot rank. The ranks may repeat. -/
theorem separated_prefix {k m d : ℕ} (p : Fin k → ℕ) (hd : 0 < d)
    (size : k * (2 * d - 1) < m - 1) :
    ∃ j, 0 < j ∧ j < m ∧ ∀ i, p i + d ≤ j ∨ j + d ≤ p i := by
  classical
  let bad := fun i : Fin k => Ico (p i + 1 - d) (p i + d)
  have per (i : Fin k) : (bad i).card ≤ 2*d-1 := by
    unfold bad
    rw [Nat.card_Ico]
    omega
  have whole : (univ.biUnion bad).card ≤ k*(2*d-1) := by
    calc
      _ ≤ ∑ i, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin k, (2*d-1) := sum_le_sum fun i _ => per i
      _ = _ := by simp
  by_contra! h
  have inc : Ico 1 m ⊆ univ.biUnion bad := by
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    obtain ⟨i,h₁,h₂⟩ := h j (by omega) hi
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have fail := (card_le_card inc).trans whole
  rw [Nat.card_Ico] at fail
  omega

/-- Specialization of the rank separation with n=m+k and n>8k²-6k+1.
The size assumption is written without truncated subtraction. -/
theorem chain_rank_cut {k m : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (size : 8*k*k+1 < m+k+6*k) :
    ∃ j, 0 < j ∧ j < m ∧ ∀ i, p i + (4*k-3) ≤ j ∨ j + (4*k-3) ≤ p i := by
  apply separated_prefix p (by omega)
  have eq : 2*(4*k-3)-1+7 = 8*k := by omega
  have eq' := congrArg (fun x => k*x) eq
  simp only [Nat.mul_add] at eq'
  have hm : m ≤ (m-1)+1 := by omega
  nlinarith

/-- Numerical implication of the one-letter count. There is a direct
input per marked arc. This argument also allows zero actual gains. -/
theorem direct_slack {ι : Type*} (F : Finset ι) (hne : F.Nonempty)
    (G L r : ι → ℕ) (k : ℕ) (hk : 0 < k)
    (hcut : ∀ i ∈ F, 4*k ≤ r i + 2)
    (hcount : ∑ i ∈ F, (r i + 2 - 2*k) * (G i + 1) ≤ 2*k * ∑ i ∈ F, L i) :
    ∃ i ∈ F, G i < L i := by
  by_contra! hn
  have step (i) (hi : i ∈ F) :
      2*k * L i < (r i + 2 - 2*k) * (G i + 1) := by
    calc
      _ < 2*k * (G i + 1) := Nat.mul_lt_mul_of_pos_left (by have := hn i hi; omega) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := hcut i hi; omega)
  have lt := sum_lt_sum_of_nonempty hne step
  rw [← mul_sum] at lt
  exact (not_lt_of_ge hcount) lt

end Adam.Dense
