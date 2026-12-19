import Prophet58.Supply

/-! Integration of a dilation against the longer-horizon beta density.
The positive part of a polynomial is enough. No derivative of the
reward function or limiting measure is needed. -/
namespace Prophet58.Score
noncomputable section
open Threshold Set MeasureTheory
set_option maxHeartbeats 2000000

variable {x y s : ℝ} {f : ℝ → ℝ}

theorem tangent (hx : 0 ≤ x) (hy : x ≤ y) (m : ℕ) :
    y^(m+1) - ((m:ℝ)+1)*(y-x)*y^m ≤ x^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have z := mul_le_mul_of_nonneg_left ih hx
    have b := mul_nonneg (sq_nonneg (y-x)) (mul_nonneg
      (show 0 ≤ (m:ℝ)+1 by positivity) (pow_nonneg (hx.trans hy) m))
    rw [Nat.cast_succ]
    simp only [pow_succ] at z ⊢
    linarith only [z,b]

theorem slope (hx : 0 ≤ x) (hy : x ≤ y) (m : ℕ) :
    ((m:ℝ)+1)*(y-x)*x^m ≤ y^(m+1) - x^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have z := mul_le_mul_of_nonneg_left ih (hx.trans hy)
    have b := mul_nonneg (sq_nonneg (y-x)) (mul_nonneg
      (show 0 ≤ (m:ℝ)+1 by positivity) (pow_nonneg hx m))
    rw [Nat.cast_succ]
    simp only [pow_succ] at z ⊢
    linarith only [z,b]

theorem endpoint (n : ℕ) {a b : ℝ} (h : ∀ s ∈ Ioo (0:ℝ) 1,
    1-(1-s)*a ≤ s^(n+1)+s^n*(1-s)*b) :
    (n:ℝ)+1-b ≤ a := by
  let S := {s : ℝ | s^n*((n:ℝ)+1-b) ≤ a}
  have c : IsClosed S :=
    isClosed_le ((continuous_id'.pow n).mul continuous_const) continuous_const
  have sub : Ioo (0:ℝ) 1 ⊆ S := by
    intro s hs
    change s^n*((n:ℝ)+1-b) ≤ a
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs.2)
    have t := slope hs.1.le hs.2.le n
    rw [one_pow] at t
    linarith only [h s hs,t]
  have included := closure_minimal sub c
  rw [closure_Ioo zero_ne_one] at included
  have u : (1:ℝ)^n*((n:ℝ)+1-b) ≤ a := included ⟨zero_le_one,le_rfl⟩
  simpa only [one_pow,one_mul] using u

def part (k m : ℕ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  x^k*(max (s-x) 0)^(m+1)*f x

theorem rescale (k m : ℕ) (hf : Continuous f) (hs : s ∈ unit) :
    (∫ x in (0:ℝ)..1, part k m s f x) =
      s^(k+m+2)*(∫ x in (0:ℝ)..1, Beta.dens k (m+1) x * f (s*x)) := by
  have c : Continuous (part k m s f) := by unfold part; fun_prop
  have e := intervalIntegral.smul_integral_comp_mul_left
    (a:=0) (b:=1) (part k m s f) s
  have tail : (∫ x in s..1, part k m s f x) = 0 := by
    have w : (∫ _ in s..1, (0:ℝ)) = 0 := by simp
    rw [← w]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs.2] at hx
    simp [part,max_eq_right (sub_nonpos.mpr hx.1)]
  rw [smul_eq_mul,mul_zero,mul_one] at e
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 s)
    (c.intervalIntegrable s 1),tail,add_zero,← e]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  have l := sub_nonneg.mpr (mul_le_of_le_one_right hs.1 hx.2)
  simp only [part,max_eq_left l,Beta.dens]
  simp only [show s-s*x=s*(1-x) by ring,
    mul_pow,pow_add]
  ring

theorem raw_estimate (k m : ℕ) (hf : Continuous f) (hn : ∀ x ∈ unit, 0 ≤ f x)
    (hs : s ∈ unit) :
    (∫ x in (0:ℝ)..1, Beta.dens k (m+1) x * f x) -
    (((m:ℝ)+1)*(1-s))*(∫ x in (0:ℝ)..1, Beta.dens k m x * f x) ≤
    s^(k+m+2)*(∫ x in (0:ℝ)..1, Beta.dens k (m+1) x * f (s*x)) := by
  have c : Continuous (part k m s f) := by unfold part;fun_prop
  have L := (dens_cont k (m+1)).mul hf
  let w := ((m:ℝ)+1)*(1-s)
  have R : Continuous fun x => w * (Beta.dens k m x * f x) :=
    continuous_const.mul ((dens_cont k m).mul hf)
  rw [← rescale k m hf hs,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (L.intervalIntegrable _ _) (R.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on zero_le_one ((L.sub R).intervalIntegrable _ _)
    (c.intervalIntegrable _ _)
  intro x hx
  have u : max (s-x) 0 ≤ 1-x :=
    max_le (sub_le_sub_right hs.2 _) (sub_nonneg.mpr hx.2)
  have t := tangent (le_max_right (s-x) 0) u m
  have b := mul_le_mul_of_nonneg_left
    (show 1-x-max (s-x) 0 ≤ 1-s by linarith only [le_max_left (s-x) 0])
    (mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (pow_nonneg (sub_nonneg.mpr hx.2) m))
  have a := mul_nonneg (pow_nonneg hx.1 k) (hn _ hx)
  dsimp only [part,Beta.dens,w]
  linarith only [mul_le_mul_of_nonneg_left t a,mul_le_mul_of_nonneg_left b a]

theorem dilation (k m : ℕ) (hf : Continuous f) (hn : ∀ x ∈ unit, 0 ≤ f x)
    (hs : s ∈ unit) :
    supply k (m+1) f-(1-s)*((k:ℝ)+m+3)*supply k m f ≤
      s^(k+m+2)*supply k (m+1) (fun x => f (s*x)) := by
  have u := mul_le_mul_of_nonneg_left (raw_estimate k m hf hn hs)
    (mul_nonneg (show 0 ≤ (k:ℝ)+m+3 by positivity) (norm_pos k (m+1)).le)
  have e := congrArg (fun z => z*((k:ℝ)+m+3)*(1-s)*
    (∫ x in (0:ℝ)..1, Beta.dens k m x*f x)) (Beta.coefficient k m)
  simp only [supply,Nat.cast_succ]
  dsimp only at e
  linarith only [u,e]

theorem reweight (k m : ℕ) (f : ℝ → ℝ) :
    ((m:ℝ)+1)*supply k (m+1) f =
      ((k:ℝ)+m+3)*supply k m (fun x => (1-x)*f x) := by
  have e : (fun x => Beta.dens k m x*((1-x)*f x)) =
      fun x => Beta.dens k (m+1) x*f x := by
    ext x
    unfold Beta.dens
    rw [pow_succ]
    ring
  rw [supply,supply,e,Nat.cast_succ]
  have u := congrArg (fun z => ((k:ℝ)+m+3)*z*
    (∫ x in (0:ℝ)..1, Beta.dens k (m+1) x*f x)) (Beta.coefficient k m)
  dsimp only at u
  linarith only [u]

theorem linear (k m : ℕ) : supply k m (fun x => x) = (k:ℝ)+1 := by
  have f : (fun x => Beta.dens k m x*x) = Beta.dens (k+1) m := by
    funext x
    unfold Beta.dens
    rw [pow_succ]
    ring
  have n := Beta.normalized (k+1) m
  have l := Beta.left_coeff k m
  unfold supply
  rw [f,← mul_assoc,← l]
  change _ * _ * Beta.mass _ _ = _
  rw [mul_comm (Beta.norm _ _) _,mul_assoc,n,mul_one]

end
end Prophet58.Score
