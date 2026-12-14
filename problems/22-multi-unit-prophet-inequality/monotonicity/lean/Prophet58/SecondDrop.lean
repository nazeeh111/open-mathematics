import Prophet58.Statement
import Prophet58.Cubic
import Prophet58.PriceTwo
import Prophet58.EntropyCeiling

/-!
A proof by rational inequalities and elementary functions for the
whole second adjacent step. The numerical output tables for the
general-horizon paper are not dependencies.
-/

namespace Prophet58.Second
noncomputable section
open Real

theorem first_moment :
    stoppedMoment (1/3) (3*log 3) (forcePrice (1/3) (log 6)) 1 2 = 25/81 := by
  let a : ℝ := 1/3
  have hs : exp (-(a*(3*log 3))) = 1/3 := by
    rw [show a*(3*log 3)=log 3 by unfold a;ring]
    exact quarter (by norm_num)
  have hi : a+(1-a)*exp (-log 6)=4/9 := by rw [quarter (by norm_num)]; norm_num [a]
  have h := demand 1 (a := a) (by norm_num [a]) (by norm_num [a])
    _ _ _ _ hs hi
  norm_num [a] at h
  linarith only [h]

theorem first_test :
    stoppedMoment (1/3) (3*log 3) (forcePrice (1/3) (log 6)) 1 2 <
      exp (-(1/2)-(3*log 3+log 6-1/2)*(29/200)) := by
  have s : exp (1/2+(3*log 3+log 6-1/2)*(29/200)) < 81/25 :=
    (exp_le_exp.mpr (by linarith only [log_three,log_six])).trans_lt exp_small
  rw [first_moment,show -(1/2:ℝ)-(3*log 3+log 6-1/2)*(29/200) =
    -(1/2+(3*log 3+log 6-1/2)*(29/200)) by ring,exp_neg,← one_div,
      lt_div_iff₀ (exp_pos _)]
  linarith only [s]

theorem tilt_test (k : ℕ) :
    ∃ s u : ℝ, 0 < s+u-1/2/(k+1:ℝ) ∧
    stoppedMoment (rate k 0) s (forcePrice (rate k 0) u) (k+1) 2 <
      exp (-(1/2)-(s+u-1/2/(k+1:ℝ))*(29/200)) := by
  have l : 1 < log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith only [exp_one_lt_d9])
  cases k with
  | zero =>
    refine ⟨3*log 3,log 6,?_,?_⟩
    · norm_num
      linarith only [l,log_pos (show (1:ℝ)<6 by norm_num)]
    · simpa [rate] using first_test
  | succ k =>
    let x := 1/((k:ℝ)+1+1)
    have e : 0 < x := by unfold x; positivity
    have h : x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    obtain ⟨ha,hb⟩ := rate_bounds (k+1) 0
    have hk : ((k+1+1:ℕ):ℝ)*x = 1 := by
      unfold x
      push_cast
      field_simp
    have hv : rate (k+1) 0 * (1+2*x)=1 := by
      unfold rate x
      push_cast
      field_simp
      ring
    refine ⟨(1+2*x)*log 4,log 4,?_,?_⟩
    · have u : 1 < log 4 :=
        (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith only [exp_one_lt_d9])
      rw [show 1/2/((↑(k+1:ℕ):ℝ)+1)=1/2*x by unfold x;push_cast;ring]
      nlinarith only [u,h,mul_pos e (log_pos (show (1:ℝ)<4 by norm_num))]
    · rw [show 1/2/((↑(k+1:ℕ):ℝ)+1)=1/2*x by unfold x;push_cast;ring]
      exact quarter_test hk e.le h ha hb hv

theorem loss (k : ℕ) :
    (29:ℝ)/200 < (k+1:ℝ)*(1-val (k+1) (k+3)) := by
  obtain ⟨C⟩ := calibration k 0
  obtain ⟨s,u,hs,ht⟩ := tilt_test k
  exact deficit_test C.allocated C.valid C.fit C.pool (Beta.half k 0)
    (z := 29/200)
    (by rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])
    hs ht

theorem slack {k : ℕ} (C : Calibration k 0) :
    3/1400 < deficit C.t - cost 2 C.t := by
  have h : Valid 2 C.p (feedback 0) 2 2 C.t := by simpa using C.valid
  rw [C.exact_deficit]
  linarith only [loss k,two_cost h]

theorem drop (k : ℕ) :
    3/(2800*(k+2:ℝ)) < val (k+1) (k+2) - val (k+1) (k+3) := by
  obtain ⟨C⟩ := calibration k 0
  have h := C.comparison
  norm_num at h
  have d := slack C
  have e : 0 < (k:ℝ)+2 := by positivity
  have g : 3/(2800*((k:ℝ)+2)) < (deficit C.t-cost 2 C.t)/(2*((k:ℝ)+2)) := by
    rw [show (2800:ℝ)*(k+2)=1400*(2*(k+2:ℝ)) by ring,← div_div]
    exact div_lt_div_of_pos_right d (by positivity)
  have u : 3/(2800*((k:ℝ)+2)) < (deficit C.t-cost 2 C.t)/2 := by
    apply g.trans_le
    apply div_le_div_of_nonneg_left (by linarith only [d]) (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right (lt_min g u) _).trans_le
    (by rw [add_comm]; exact h))

theorem original_drop {K : ℕ} (hk : 1 ≤ K) :
    3/(2800*(K+1:ℝ)) < IID.ratioInf K (K+1) - IID.ratioInf K (K+2) := by
  rw [IID.original (by omega : K ≤ K+1),IID.original (by omega : K ≤ K+2)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [Nat.cast_succ,show (k:ℝ)+1+1=k+2 by ring]
  exact drop k

end
end Prophet58.Second
