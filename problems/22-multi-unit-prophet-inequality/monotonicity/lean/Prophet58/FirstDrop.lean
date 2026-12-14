import Prophet58.Statement

/-! State the stronger ternary-law bound directly in the i.i.d. model. -/
namespace Prophet58.First
noncomputable section

theorem drop (n : ℕ) :
    3/(512*(n+2:ℝ)) ≤ val (n+1) (n+1) - val (n+1) (n+2) := by
  let D := Ternary.witness n
  have he := D.additive (Ternary.witness_param n)
  have hp := prophet_min D.law (n+1) n
  have hv := val_upper D.law (n+1) n
  have ht : 0 < prophet D.law (n+2) (n+1) := D.law.positive.trans_le hp
  have hu : prophet D.law (n+2) (n+1) ≤ (n+2:ℝ)*2 := by
    apply le_trans (prophet_max D.law (n+2) (n+1))
    push_cast
    exact mul_le_mul_of_nonneg_left
      (by rw [D.first_moment]; linarith only [D.r_le,D.q_le]) (by positivity)
  have hb : 3/(512*(n+2:ℝ)) * prophet D.law (n+2) (n+1) ≤ 3/256 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hu]
  rw [full_val]
  apply le_sub_comm.mpr
  exact hv.trans ((div_le_iff₀ ht).mpr (by linarith only [he,hb]))

theorem original_drop {K : ℕ} (hk : 1 ≤ K) :
    3/(512*(K+1:ℝ)) ≤ IID.ratioInf K K - IID.ratioInf K (K+1) := by
  rw [IID.original le_rfl,IID.original (by omega : K ≤ K+1)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [Nat.cast_succ,show (k:ℝ)+1+1=k+2 by ring]
  exact drop k

end
end Prophet58.First
