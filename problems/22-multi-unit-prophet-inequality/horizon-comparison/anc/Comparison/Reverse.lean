import Comparison.Entropy

/-! Turn the concavity inequality back into a comparison of real
feedback jumps. The test can be made entirely at integer endpoints. -/
namespace Prophet58.Support.Reverse
noncomputable section
open Set Real Channel Affine
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600

variable {m l k b g g' : ℕ} {z w a d t : ℝ}

theorem representation (h : 0 < a) (m : ℕ) :
    inverse (((m:ℝ)+1)*a^(m+2)) (1/((m:ℝ)+2)) = ((m:ℝ)+2)*a^(m+1) := by
  rw [← exp_log (show 0 < ((m:ℝ)+2)*a^(m+1) by positivity)]
  unfold inverse
  apply congrArg Real.exp
  have e : 1-1/((m:ℝ)+2) = ((m:ℝ)+1)/(m+2) := by field_simp; ring
  unfold power
  rw [e,log_mul (by positivity) (by positivity),log_pow,
    log_div (by positivity) (by positivity),log_div one_ne_zero (by positivity),log_one,
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  field_simp
  ring

theorem extremum (m : ℕ) (zl : 1 ≤ z) (zu : z ≤ (m:ℝ)+1) :
    ∃ a ∈ Icc (0:ℝ) 1, 0 < a ∧ ((m:ℝ)+1)*a^(m+2) = z ∧
      inverse z (1/((m:ℝ)+2)) = ((m:ℝ)+2)*a^(m+1) := by
  have e : Continuous (fun t : ℝ => ((m:ℝ)+1)*t^(m+2)) := by fun_prop
  obtain ⟨a,h,p⟩ := intermediate_value_Icc zero_le_one e.continuousOn
    (show z ∈ Icc (((m:ℝ)+1)*(0:ℝ)^(m+2)) (((m:ℝ)+1)*(1:ℝ)^(m+2)) by
      simpa using And.intro (zero_le_one.trans zl) zu)
  have pos : 0 < a := by
    rcases h.1.eq_or_lt with f|f
    · simp [← f] at p
      linarith only [p,zl]
    exact f
  refine ⟨a,h,pos,p,?_⟩
  rw [← p]
  exact representation pos m

theorem upper (zl : 1 ≤ z) (zu : z ≤ (m:ℝ)+1)
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2) (hh : z ≤ feedback m w) :
    1+feedback m w-w ≤ 1+z-inverse z (1/((m:ℝ)+2)) := by
  obtain ⟨a,_,pa,h,e⟩ := extremum m zl zu
  obtain ⟨d,hd,f,v⟩ := Pair.chart m wl wh
  have p : 0 < d := by
    rcases hd.1.eq_or_lt with c|c
    · rw [v,← c,zero_pow (by omega : m+2 ≠ 0),mul_zero] at hh
      linarith only [zl,hh]
    exact c
  have r := Affine.tangent (m+1) pa.le p.le
  push_cast at r
  have g : feedback m w = d*w-d^(m+2) := by
    rw [v,f,pow_succ d (m+1)]
    ring
  rw [e]
  apply le_of_mul_le_mul_left _ p
  linarith only [h,r,g,mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hh)]

theorem atEnd (z0 : 1 ≤ (b:ℝ)/S) (z1 : (b:ℝ)/S ≤ (m:ℝ)+1)
    (ok : jumpOK (m+1) b g = true) :
    1+b/(S:ℝ)-inverse (b/(S:ℝ)) (1/((m:ℝ)+2)) ≤ g/(S:ℝ) := by
  obtain ⟨a,ha,p,f,e⟩ := extremum m z0 z1
  have r : guard (m+2) 0 (1+b/(S:ℝ)) (g/(S:ℝ)) := by
    rcases le_or_gt S g with h|h
    · have a := at_one (p:=0) (m+2)
        (show (1:ℝ)-0 ≤ 1+b/(S:ℝ) by linarith only [z0])
      have u := (one_le_div S_pos).mpr (Nat.cast_le.mpr h)
      refine ⟨zero_le_one.trans u,fun x hx => (a.2 x hx).trans ?_⟩
      exact mul_le_mul_of_nonneg_left u (by simpa using hx.1)
    exact rectangle_guard ok h
  have t := r.2 a ha
  rw [e]
  apply le_of_mul_le_mul_left _ p
  rw [← f] at t ⊢
  rw [pow_succ a (m+1)] at t ⊢
  linarith only [t]

theorem interpolate (z0 : 1 ≤ (b:ℝ)/S)
    (z1 : (b:ℝ)/S ≤ (l:ℝ)+1) (z2 : (b:ℝ)/S ≤ (k:ℝ)+1)
    (lo : jumpOK (l+1) b g = true) (hi : jumpOK (k+1) b g' = true)
    (tl : 0 ≤ t) (th : t ≤ 1)
    (eq : 1/((m:ℝ)+2)=(1-t)*(1/((l:ℝ)+2))+t*(1/((k:ℝ)+2)))
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2) (hh : (b:ℝ)/S ≤ feedback m w) :
    1+feedback m w-w ≤ (1-t)*(g/(S:ℝ))+t*(g'/(S:ℝ)) := by
  have e := div_nonneg (Nat.cast_nonneg (α:=ℝ) b) S_pos.le
  have l1 : 1/((l:ℝ)+2) ∈ Ioc (0:ℝ) (1/(1+b/(S:ℝ))) :=
    ⟨by positivity,one_div_le_one_div_of_le (by positivity) (by linarith only [z1])⟩
  have k1 : 1/((k:ℝ)+2) ∈ Ioc (0:ℝ) (1/(1+b/(S:ℝ))) :=
    ⟨by positivity,one_div_le_one_div_of_le (by positivity) (by linarith only [z2])⟩
  have g0 : (b:ℝ)/S ≤ (m:ℝ)+1 := by
    obtain ⟨d,h,_,v⟩ := Pair.chart m wl wh
    rw [v] at hh
    exact hh.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h.1 h.2))
  apply le_trans (upper z0 g0 wl wh hh)
  rw [eq]
  exact (chord z0 l1 k1 tl th).trans (add_le_add
    (mul_le_mul_of_nonneg_left (atEnd z0 z1 lo) (sub_nonneg.mpr th))
    (mul_le_mul_of_nonneg_left (atEnd z0 z2 hi) tl))

end
end Prophet58.Support.Reverse

