import Cubic.IrregularForm
import Mathlib.Data.Matrix.Rank

/-! The two rank certificates have the same dimension. -/
noncomputable section
namespace Cubic.Irregular
open Finset Matrix
open scoped Matrix

theorem rank_three : M.rank = 3 := by
  obtain ⟨⟨X,Y,h⟩,⟨T,ht⟩⟩ := rank_certificates
  apply le_antisymm
  · rw [h]
    exact (rank_mul_le_left X Y).trans X.rank_le_width
  · have hr : (T * M * Tᵀ).rank = 3 := by
      rw [ht,rank_diagonal,Fintype.card_subtype]
      have hn : ∀ i : Fin 3, ![(524288 : ℝ),-262144,-262144] i ≠ 0 := by
        intro i
        fin_cases i <;> norm_num
      simp [hn]
    exact hr.symm.trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

theorem counts {d : Fin 6 → ℝ} (hp : (univ.filter fun i => 0 < d i).card = 1)
    (hr : Fintype.card {i // d i ≠ 0} = 3) :
    (univ.filter fun i => d i < 0).card = 2 ∧ (univ.filter fun i => d i = 0).card = 3 := by
  rw [Fintype.card_subtype] at hr
  let S := univ.filter fun i => d i ≠ 0
  have h₁ : S.filter (fun i => 0 < d i) = univ.filter (fun i => 0 < d i) := by
    ext i
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h.ne',h⟩⟩
  have h₂ : S.filter (fun i => ¬ 0 < d i) = univ.filter (fun i => d i < 0) := by
    ext i
    simp only [S,mem_filter,mem_univ,true_and,not_lt]
    exact ⟨fun h => lt_of_le_of_ne h.2 h.1,fun h => ⟨h.ne,h.le⟩⟩
  have h := filter_card_add_filter_neg_card_eq_card (s := S) (fun i => 0 < d i)
  rw [h₁,h₂,hp,show S.card = 3 from hr] at h
  have h' := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => d i = 0)
  rw [card_univ,Fintype.card_fin] at h'
  change _ + S.card = 6 at h'
  rw [show S.card = 3 from hr] at h'
  omega

end Cubic.Irregular
