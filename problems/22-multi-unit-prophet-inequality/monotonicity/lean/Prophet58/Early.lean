import Prophet58.FirstDrop
import Prophet58.ThirdDrop

/-! The first three comparisons at every capacity in the original model. -/

namespace Prophet58.IID
noncomputable section
open Real

theorem early {K : ℕ} (hk : 1 ≤ K) :
    3/(512*(K+1:ℝ)) ≤ ratioInf K K - ratioInf K (K+1) ∧
    3/(2800*(K+1:ℝ)) < ratioInf K (K+1) - ratioInf K (K+2) ∧
    1/(1500*(K+2:ℝ)) < ratioInf K (K+2) - ratioInf K (K+3) :=
  ⟨First.original_drop hk,Second.original_drop hk,Third.original_drop hk⟩

theorem adjacent_early {K T : ℕ} (hk : 1 ≤ K) (ht : K ≤ T) (hu : T ≤ K+2) :
    requested K T ≤ ratioInf K T - ratioInf K (T+1) := by
  rcases (show T=K ∨ T=K+1 ∨ T=K+2 by omega) with rfl|rfl|rfl
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    exact first_drop k
  · refine le_trans ?_ (Second.original_drop hk).le
    unfold requested
    push_cast
    refine le_trans (mul_le_of_le_one_right (by positivity)
      (sqrt_le_one.mpr ?_)) ?_
    · rw [show (K:ℝ)+1+1-K=2 by ring,div_le_iff₀ (by positivity)]
      linarith only [Nat.cast_nonneg (α := ℝ) K]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [Nat.cast_nonneg (α := ℝ) K]
  · refine le_trans ?_ (Third.original_drop hk).le
    unfold requested
    push_cast
    have h : √((K:ℝ)/((K+2+1:ℝ)*(K+2+1-K))) ≤ 2/3 := by
      rw [show (K:ℝ)+2+1-K=3 by ring,Real.sqrt_le_iff]
      refine ⟨by norm_num,?_⟩
      rw [div_le_iff₀ (by positivity)]
      linarith only [Nat.cast_nonneg (α := ℝ) K]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp; ring)

end
end Prophet58.IID
