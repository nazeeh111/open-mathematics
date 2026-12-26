import Direct.SliceFunds
import Direct.SliceMoments

/-! Aggregate estimate for priced coefficient systems and the distinguishing index. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {I J : Type} [DecidableEq I] {v : I → ℕ}
    {L : Finset J} {F : Finset (Finset I)} {Q D k V : ℕ}
    {side : J → ℕ} {marks : J → Finset I}
    {price bill : Finset I → ℕ}

/-- The finite aggregate estimate with all denominators cleared.
The input tree is represented by the list of its zero paths, their
marked positions and the product of their strong side costs. -/
theorem total (p : 1 ≤ Q) (size : ∀ s ∈ F, s.card ≤ 3)
    (pri : ∀ j ∈ L, ∀ i ∈ marks j, 2 ≤ v i)
    (cap : (∑ j ∈ L, side j * ∏ i ∈ marks j, v i) ≤ 2*k*V)
    (fee : ∀ s ∈ F, 2^(price s) ≤ (∏ i ∈ s, v i)^9)
    (cov : ∀ s ∈ F, bill s ≤ 2*D*(16*massAt L side marks s)^Q) :
    (∑ s ∈ F, 2^(Q*price s)*bill s) ≤ D*(2048*k*V)^(9*Q) := by
  have l : (∑ s ∈ F, 16*massAt L side marks s * ∏ i ∈ s, v i) ≤
        1024*k*V := by
    simp only [mul_assoc 16, ← mul_sum]
    have u := Nat.mul_le_mul_left 16 (weighted_sum size pri cap)
    exact u.trans (by
      simp only [← mul_assoc]
      exact Nat.mul_le_mul_right V (Nat.mul_le_mul_right k (by decide)))
  have t := aggregate (a := fun s => 16 * massAt L side marks s * ∏ i ∈ s, v i) p
    (fun s h => funded (fee s h) (cov s h)) l
  exact t.trans_eq (by rw [show 2*(1024*k*V) = 2048*k*V by ring])

omit [DecidableEq I] in
theorem witness_index
    (K : Finset I → ℕ) (c d : Finset I → ℤ)
    (A B : Finset I)
    (mono : ∀ S T, S ⊆ T → K S ≤ K T)
    (a : A ≠ ∅ → c A ≠ 0) (b : B ≠ ∅ → d B ≠ 0)
    (sa : ∀ S, ¬ S ⊆ A → c S = 0)
    (sb : ∀ S, ¬ S ⊆ B → d S = 0)
    (bad : A = B → c A ≠ d A) :
    ∃ S, (S = A ∨ S = B) ∧ c S ≠ d S ∧ max (K A) (K B) ≤ K S := by
  by_cases z : A = B
  · exact ⟨A, Or.inl rfl, bad z, by simp [z]⟩
  have l : ¬ A ⊆ B → c A ≠ d A := by
    intro h u
    exact a (fun e => h (by rw [e]; exact empty_subset _)) (u.trans (sb A h))
  have r : ¬ B ⊆ A → c B ≠ d B := by
    intro h u
    exact b (fun e => h (by rw [e]; exact empty_subset _)) (u.symm.trans (sa B h))
  by_cases p : A ⊆ B
  · exact ⟨B,Or.inr rfl,r (fun e => z (Subset.antisymm p e)),max_le (mono _ _ p) le_rfl⟩
  by_cases q : B ⊆ A
  · exact ⟨A,Or.inl rfl,l p,max_le le_rfl (mono _ _ q)⟩
  rcases le_total (K A) (K B) with e|e
  · exact ⟨B,Or.inr rfl,r q,max_le e le_rfl⟩
  exact ⟨A,Or.inl rfl,l p,max_le le_rfl e⟩

end Direct.Slice
