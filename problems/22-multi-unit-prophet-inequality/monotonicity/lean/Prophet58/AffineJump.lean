import Prophet58.AffineStep

/-! The polynomial test for a common jump is a family of linear
inequalities in the grid coordinate. Increasing the rejection
budget weakens these inequalities in the required direction. -/
namespace Prophet58.Affine
noncomputable section
open Set

variable {w z d x c G p u v : ℝ} {m L M : ℕ}

theorem tangent (n : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ((n:ℝ)+1)*a^n*t ≤ t^(n+1) + n*a^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have A := mul_le_mul_of_nonneg_left ih ht
    have B := mul_nonneg (show 0 ≤ ((n:ℝ)+1)*a^n by positivity) (sq_nonneg (t-a))
    rw [Nat.cast_succ,pow_succ t (n+1),pow_succ a (n+1)]
    rw [pow_succ a n] at A ⊢
    linarith only [A,B]

theorem parametrization (m : ℕ) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) :
    0 ≤ 1+feedback m w-w ∧
      ∃ d ∈ Icc (0:ℝ) 1, feedback m w=d*w-d^(m+2) := by
  have h : Continuous (takeMass m) := by unfold takeMass; fun_prop
  obtain ⟨d,hd,e⟩ := intermediate_value_Icc zero_le_one h.continuousOn
    (show w ∈ Icc (takeMass m 0) (takeMass m 1) from by simpa [takeMass] using And.intro hw hu)
  rw [← e,feedback_at m hd.1]
  have j := tangent (m+1) hd.1 zero_le_one
  push_cast at j
  rw [one_pow] at j
  unfold takeMass passMass
  constructor
  · linarith only [j]
  · refine ⟨d,hd,?_⟩
    rw [pow_succ d (m+1)]
    ring

def guard (M : ℕ) (p x G : ℝ) :=
  0 ≤ G ∧ ∀ d ∈ Icc (0:ℝ) 1, 1-d^M-(1-d)*x ≤ (p+(1-p)*d)*G

theorem guard.expand (h : guard L p x G) (hl : M ≤ L) (hxp : x ≤ w) (hpc : p ≤ c) :
    guard M c w G := by
  refine ⟨h.1,fun d hd => ?_⟩
  have a := pow_le_pow_of_le_one hd.1 hd.2 hl
  have b := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hxp)
  have g := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hpc)) h.1
  linarith only [h.2 d hd,a,b,g]

theorem at_one (M : ℕ) (hx : 1-p ≤ x) : guard M p x 1 := by
  refine ⟨zero_le_one,fun d hd => ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hd.2), pow_nonneg hd.1 M]

theorem at_top (m : ℕ) (p : ℝ) : guard (m+1) p ((m:ℝ)+1) 0 := by
  refine ⟨le_rfl,fun d hd => ?_⟩
  have h := tangent m (a := 1) zero_le_one hd.1
  simp only [one_pow] at h
  linarith only [h]

theorem fraction_test (m : ℕ) (hu : 0 < u) (hv : 0 ≤ v)
    (test : u^(m+1) ≤ v^m) (hd : 0 ≤ d) :
    ((m:ℝ)+1)*u*d ≤ d^(m+1)+m*v := by
  let a := v/u
  have ha : 0 ≤ a := div_nonneg hv hu.le
  have prod : a * u = v := div_mul_cancel₀ v hu.ne'
  have le : u ≤ a^m := by
    unfold a
    rw [div_pow,le_div_iff₀ (by positivity),mul_comm,← pow_succ]
    exact test
  have h := tangent m ha hd
  have e : (a^m-u)*d^(m+1) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr le) (pow_nonneg hd _)
  apply le_of_mul_le_mul_left _ (hu.trans_le le)
  rw [← prod]
  rw [pow_succ a m] at h
  linarith only [e,mul_le_mul_of_nonneg_left h hu.le]

theorem origin (m : ℕ) (h : 0 ≤ G) (hu : 0 < u) (hv : 0 ≤ v)
    (left : ((m:ℝ)+1)*u=x-(1-p)*G) (right : (m:ℝ)*v=x-1+p*G)
    (test : u^(m+1) ≤ v^m) : guard (m+1) p x G := by
  refine ⟨h,fun d hd => ?_⟩
  have f := fraction_test m hu hv test hd.1
  rw [left,right] at f
  linarith only [f]

end
end Prophet58.Affine
