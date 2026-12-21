import Prophet58.TiltLoss

/-! A two-sided sufficient condition for a zero debit. This condition
is checked before averaging against the label distribution. -/

namespace Prophet58.Tilt
noncomputable section
open Set

def pivot (m : ℕ) (u : ℝ) :=
  ((m:ℝ)+1)*(u ^ (((m+1:ℕ):ℝ)⁻¹))^(m+2)

theorem pivot_le (m : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    pivot m u ≤ ((m:ℝ)+1)*u := by
  let d := u ^ (((m+1:ℕ):ℝ)⁻¹)
  have e : d^(m+1) = u := Real.rpow_inv_natCast_pow hu.1 (by omega)
  have hd : d ≤ 1 := Real.rpow_le_one hu.1 hu.2 (by positivity)
  change ((m:ℝ)+1)*d^(m+2) ≤ _
  rw [pow_succ d (m+1),e]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu.1 hd) (by positivity)

theorem mixed (m : ℕ) (q x : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Beta.slice m q 0 1 x ≤ q*(x*(((m:ℝ)+2)*u)+(1-x)*pivot m u)
        + x*(((m:ℝ)+2)*(1-u)) := by
  let d := u ^ (((m+1:ℕ):ℝ)⁻¹)
  have e : d^(m+1) = u := Real.rpow_inv_natCast_pow hu.1 (by omega)
  have hd : 0 ≤ d := Real.rpow_nonneg hu.1 _
  have hd' : d ≤ 1 := Real.rpow_le_one hu.1 hu.2 (by positivity)
  have a := (Beta.slice_bound m q x (le_refl 0) hd).trans (min_le_right _ _)
  have b := (Beta.slice_bound m q x hd hd').trans (min_le_left _ _)
  simp only [zero_pow (show m+1≠0 by omega),zero_pow (show m+2≠0 by omega),
    sub_zero,e,one_pow] at a b
  have c : Continuous (Beta.densityTerm m q x) := by unfold Beta.densityTerm; fun_prop
  have h : Beta.slice m q 0 1 x = Beta.slice m q 0 d x + Beta.slice m q d 1 x := by
    unfold Beta.slice
    rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  rw [h]
  exact add_le_add a b

theorem corners {a b c d t : ℝ} (h₁ : t ≤ a+c) (h₂ : t ≤ a+d)
    (h₃ : t ≤ b+c) (h₄ : t ≤ b+d) : t ≤ min a b + min c d := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,← sub_le_iff_le_add']
    exact le_min (sub_le_iff_le_add'.mpr h₁) (sub_le_iff_le_add'.mpr h₂)
  · rw [min_eq_right h,← sub_le_iff_le_add']
    exact le_min (sub_le_iff_le_add'.mpr h₃) (sub_le_iff_le_add'.mpr h₄)

theorem beta_pool (k m : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    aggregate k m (Beta.slice m q 0 1) = ((m:ℝ)+2)*Beta.capped q (k+m+2) (k+1) := by
  have b : (∫ p in (0:ℝ)..1, Beta.dens k (m+1) p * Beta.slice m q 0 1 p) =
      ((m:ℝ)+1)*((m:ℝ)+2)*Beta.splitIntegral k m q := by
    unfold Beta.splitIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only [Beta.dens,Beta.slice,Beta.densityTerm]
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  rw [aggregate,b,Beta.split_benchmark k m hq.1 hq.2]
  ring

namespace Profile
variable {m : ℕ} (G : Profile m)

def enclosed := ∀ u ∈ Icc (0:ℝ) 1,
    pivot m u ≤ G.f u ∧ pivot m (1-u) ≤ (m:ℝ)+1-G.f u

theorem dominates (h : G.enclosed) {q x : ℝ} (hq : 0 ≤ q) (hx : x ≤ 1) :
    Beta.slice m q 0 1 x ≤ G.floorAt q x := by
  apply G.le_floor
  intro u hu
  have hv : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have a := Beta.slice_bound m q x (le_refl 0) zero_le_one
  simp only [one_pow,zero_pow (show m+1≠0 by omega),zero_pow (show m+2≠0 by omega),
    sub_zero,mul_one] at a
  obtain ⟨hl,hr⟩ := h u hu
  have hs := mul_nonneg hq (sub_nonneg.mpr hx)
  unfold rowsAt split layer
  apply corners
  · linarith only [a.trans (min_le_left _ _)]
  · linarith only [mixed m q x hv,mul_le_mul_of_nonneg_left hr hs]
  · linarith only [mixed m q x hu,mul_le_mul_of_nonneg_left hl hs]
  · linarith only [a.trans (min_le_right _ _)]

theorem free (h : G.enclosed) (k : ℕ) : G.debit k = 0 := by
  apply (G.debit_zero k).mpr
  intro q hq
  have e := Threshold.supply_mono k (m+1) (Beta.continuous_slice m q 0 1)
    (G.floor_cont q) (fun _ hx => G.dominates h hq.1 hx.2)
  rw [Threshold.supplied,Threshold.supplied,beta_pool k m hq] at e
  exact sub_nonpos.mpr e

def line (m : ℕ) : Profile m where
  f := fun u => ((m:ℝ)+1)*u
  cont := by fun_prop
  left := by simp
  right := by simp
  range := fun u hu => ⟨mul_nonneg (by positivity) hu.1,
    mul_le_of_le_one_right (by positivity) hu.2⟩

theorem line_free (k m : ℕ) : (line m).debit k = 0 := by
  apply free
  intro u hu
  refine ⟨pivot_le m hu,?_⟩
  have a : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  exact (pivot_le m a).trans (le_of_eq (by simp only [line]; ring))

end Profile
end
end Prophet58.Tilt
