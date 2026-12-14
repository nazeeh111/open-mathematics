import Prophet58.ThirdSingle
import Prophet58.ThirdBase
import Prophet58.ThirdPrice

/-!
End-to-end comparison with three rejections at the longer horizon.
No outputs of the general-purpose bounding programs are used here.
-/

namespace Prophet58.Third
noncomputable section
open Real

theorem loss {k : ℕ} (hk : 2 ≤ k) :
    202/1000 < (k+1:ℝ)*(1-val (k+1) (k+1+3)) := by
  let x := 1/((k:ℝ)+1)
  have t : (2:ℝ) ≤ k := by exact_mod_cast hk
  have e : 0 < x := by unfold x; positivity
  have q : x ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by linarith only [t])
  have ep : ((k:ℝ)+1)*x = 1 := by unfold x;field_simp
  have hK : (↑(k+1:ℕ):ℝ)*x = 1 := by rwa [Nat.cast_succ]
  have hH : info k 1 ≤ H x := by
    have h := Beta.fourth k 1
    norm_num at h
    exact h.trans (Hbound ep (by positivity) e.le q)
  obtain ⟨ha,hb⟩ := rate_bounds k 1
  have hv : rate k 1*(1+3*x) = 1 := by
    unfold rate x
    push_cast
    field_simp
  obtain ⟨C⟩ := calibration k 1
  have g : H x/(k+1:ℝ)=H x*x := by unfold x; ring
  apply deficit_test C.allocated C.valid C.fit C.pool hH
    (s := (1+3*x)*log 3) (u := log 4)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [t]
  · have u : 1 < log 4 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith only [exp_one_lt_d9])
    have v : H x ≤ 1 := by unfold H;linarith only [sq_nonneg x]
    rw [g]
    linarith only [u,q,mul_le_mul_of_nonneg_right v e.le,mul_pos
      (show 0 < 1+3*x by positivity) (log_pos (show (1:ℝ)<3 by norm_num))]
  · rw [g]
    exact test hK e.le q ha hb hv

theorem slack {k : ℕ} (C : Calibration k 1) :
    1/500 < deficit C.t - cost 3 C.t := by
  have v : Valid 3 C.p (feedback 1) 3 3 C.t := by convert C.valid using 1 <;> norm_num
  rw [C.exact_deficit]
  rcases eq_or_ne k 0 with h | h
  · subst k
    have e := (one_slot v C.fit).2.2.2 rfl
    linarith only [loss_one,e]
  · have d : 202/1000 < (k+1:ℝ)*(1-val (k+1) (k+1+3)) := by
      rcases eq_or_ne k 1 with e | e
      · subst k
        exact loss_two
      · exact loss (by omega)
    linarith only [d,three_cost v]

theorem drop (k : ℕ) :
    1/(1500*(k+3:ℝ)) < val (k+1) (k+3) - val (k+1) (k+4) := by
  obtain ⟨C⟩ := calibration k 1
  have h := C.comparison
  norm_num at h
  have d := slack C
  have g : 1/(1500*((k:ℝ)+3)) < (deficit C.t-cost 3 C.t)/(3*((k:ℝ)+3)) := by
    rw [show (1500:ℝ)*(k+3)=500*(3*(k+3:ℝ)) by ring,← div_div]
    exact div_lt_div_of_pos_right d (by positivity)
  have u : 1/(1500*((k:ℝ)+3)) < (deficit C.t-cost 3 C.t)/3 := by
    apply g.trans_le
    apply div_le_div_of_nonneg_left (by linarith only [d]) (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [show (k:ℝ)+1+2=k+3 by ring] at h
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right (lt_min g u) _).trans_le
    (by rw [add_comm]; exact h))

theorem original_drop {K : ℕ} (hk : 1 ≤ K) :
    1/(1500*(K+2:ℝ)) < IID.ratioInf K (K+2) - IID.ratioInf K (K+3) := by
  rw [IID.original (by omega : K ≤ K+2),IID.original (by omega : K ≤ K+3)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [Nat.cast_succ,show (k:ℝ)+1+2=k+3 by ring]
  exact drop k

end
end Prophet58.Third
