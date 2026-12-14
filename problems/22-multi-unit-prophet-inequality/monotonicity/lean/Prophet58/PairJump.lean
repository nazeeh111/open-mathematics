import Prophet58.PairCurves

/-! The offset after rejection determines the applicable column. -/
namespace Prophet58.Pair
noncomputable section
open Set

theorem chart (m : ℕ) {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) :
    ∃ d ∈ Icc (0:ℝ) 1, w = ((m:ℝ)+2)*d^(m+1) ∧ feedback m w = ((m:ℝ)+1)*d^(m+2) := by
  have h : Continuous (takeMass m) := by unfold takeMass; fun_prop
  obtain ⟨d,hd,e⟩ := intermediate_value_Icc zero_le_one h.continuousOn
    (show w ∈ Icc (takeMass m 0) (takeMass m 1) from by simpa [takeMass] using And.intro hw hu)
  refine ⟨d,hd,e.symm,?_⟩
  rw [← e,feedback_at m hd.1]
  rfl

theorem jump {m : ℕ} {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) :
    0 ≤ 1+feedback m w-w := by
  obtain ⟨d,hd,e,h⟩ := chart _ hw hu
  rw [h,e]
  exact jump_nonneg _ hd.1

theorem bounds_tick {i j b : ℕ} {N v : ℝ} (hn : 256 ≤ N) (hv : 0 ≤ v)
    (hl : (b:ℝ)+1-j/4 ≤ N*v) (ht : (i:ℝ) ≤ instant N (b+1)) :
    tick (i-j) ≤ v := by
  rcases le_total i j with a|a
  · simpa [Nat.sub_eq_zero_of_le a,tick] using hv
  have hn' : 0 < N := by linarith
  rw [instant,Nat.cast_succ,le_div_iff₀ hn'] at ht
  rw [tick,Nat.cast_sub a,div_le_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_right _ hn'
  linarith only [ht,hl,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) j)]

theorem jump_clear {m j b : ℕ} {w : ℝ}
    (hm : 252 ≤ m) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2)
    (h : (b:ℝ)+1-j/4 ≤ feedback m w) :
    clear (instant (m+4:ℝ) (b+1)) j (1+feedback m w-w) := by
  obtain ⟨d,hd,e,a⟩ := chart _ hw hu
  rw [a,e]
  intro i hi
  apply profile_gate _ _ _ hd.1 hd.2
  have t := pow_nonneg hd.1 (m+2)
  have b : (252:ℝ) ≤ m := by exact_mod_cast hm
  exact bounds_tick (by linarith only [b]) t (by linarith only [t,a,h]) hi

end
end Prophet58.Pair
