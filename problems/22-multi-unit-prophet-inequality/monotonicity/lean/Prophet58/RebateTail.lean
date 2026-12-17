import Prophet58.RebatePool
import Prophet58.RebateCost

/-! Quantitative four-choice comparison above the finite range. -/
namespace Prophet58.Rebate
noncomputable section

def lowerGap (T : ℕ) : ℝ := 1/(50*T*(T-3:ℝ))

theorem slack (grid : Moment.Jet.cover 8 0 0 2 = true) (cert : Certified) {m : ℕ} (hm : 114 ≤ m) (C : Calibration 3 m) :
    1/50 < deficit C.t-cost (m+2) C.t := by
  have hn : 120 ≤ (m:ℝ)+6 := by
    linarith only [show (114:ℝ) ≤ m by exact_mod_cast hm]
  have e := net_bound cert hn C
  unfold net at e
  linarith only [e,pooled grid hm C,loss grid hm C]

theorem beyond (grid : Moment.Jet.cover 8 0 0 2 = true) (cert : Certified) {T : ℕ} (h : 119 ≤ T) :
    lowerGap T < val 4 T - val 4 (T+1) := by
  obtain ⟨m,hm,e⟩ : ∃ m : ℕ, 114 ≤ m ∧ T=3+m+2 := ⟨T-5,by omega,by omega⟩
  obtain ⟨C⟩ := calibration 3 m
  let z := deficit C.t - cost (m+2) C.t
  have u : 1/50 < z := slack grid cert hm C
  have a : lowerGap T < z/((m+2:ℝ)*(3+m+2:ℝ)) := by
    rw [lowerGap,e]
    push_cast
    rw [show (50:ℝ)*(3+m+2)*(3+m+2-3) =
      50*((m+2:ℝ)*(3+m+2:ℝ)) by ring,← div_div]
    exact div_lt_div_of_pos_right u (by positivity)
  have b : lowerGap T < z/(m+2:ℝ) := by
    refine a.trans_le (div_le_div_of_nonneg_left
      ((show (0:ℝ) ≤ 1/50 by norm_num).trans u.le) (by positivity) ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have d := C.comparison
  rw [e] at a b ⊢
  dsimp only at d
  rw [Nat.cast_ofNat] at d
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right (lt_min a b) _).trans_le
    (by rw [add_comm]; exact d))

end
end Prophet58.Rebate
