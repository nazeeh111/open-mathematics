import Prophet58.StripPool
import Prophet58.StripCost

/-! Quantitative three-choice comparison above the finite range. -/
namespace Prophet58.Strip
noncomputable section

def lowerGap (T : ℕ) : ℝ := 1/(100*T*(T-2:ℝ))

theorem slack (cert : Certified) {m : ℕ} (hm : 211 ≤ m) (C : Calibration 2 m) :
    1/100 < deficit C.t-cost (m+2) C.t := by
  have hn : 216 ≤ (m:ℝ)+5 := by
    linarith only [show (211:ℝ) ≤ m by exact_mod_cast hm]
  have e := net_bound cert hn C
  have u := C.exact_deficit
  unfold net at e
  norm_num at u
  linarith only [e,pooled hm C,u,Triple.loss m (by omega)]

theorem beyond (cert : Certified) {T : ℕ} (h : 215 ≤ T) :
    lowerGap T < val 3 T - val 3 (T+1) := by
  obtain ⟨m,hm,e⟩ : ∃ m : ℕ, 211 ≤ m ∧ T=2+m+2 := ⟨T-4,by omega,by omega⟩
  obtain ⟨C⟩ := calibration 2 m
  let z := deficit C.t - cost (m+2) C.t
  have u : 1/100 < z := slack cert hm C
  have a : lowerGap T < z/((m+2:ℝ)*(2+m+2:ℝ)) := by
    rw [lowerGap,e]
    push_cast
    rw [show (100:ℝ)*(2+m+2)*(2+m+2-2) =
      100*((m+2:ℝ)*(2+m+2:ℝ)) by ring,← div_div]
    exact div_lt_div_of_pos_right u (by positivity)
  have b : lowerGap T < z/(m+2:ℝ) := by
    refine a.trans_le (div_le_div_of_nonneg_left
      ((show (0:ℝ) ≤ 1/100 by norm_num).trans u.le) (by positivity) ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have d := C.comparison
  rw [e] at a b ⊢
  dsimp only at d
  rw [Nat.cast_ofNat] at d
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right (lt_min a b) _).trans_le
    (by rw [add_comm]; exact d))

end
end Prophet58.Strip
