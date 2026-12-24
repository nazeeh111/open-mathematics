import Prophet58.GateComplete

/-! Supporting lines for the posterior deletion problem. The curvature
term uses only the integer power M. We allow downward rounding of the
slope and upward rounding of the intercept in a certified minorant. -/

namespace Prophet58.Polar
noncomputable section
open Set Gate

theorem power (n : ℕ) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    ((n:ℝ)+1)*d^n*t ≤ t^(n+1) + n*d^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left ih ht
    have b : 0 ≤ ((n:ℝ)+1)*d^n*(t-d)^2 := by positivity
    rw [Nat.cast_succ]
    simp only [pow_succ] at a ⊢
    linarith only [a,b]

variable {m j b : ℕ} {t p cap u v x y w A B C : ℝ}

theorem contact (m : ℕ) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) :
    ∃ d ∈ Icc (0:ℝ) 1, feedback m w = d*w-d^(m+2) := by
  obtain ⟨d,hd,e,h⟩ := Pair.chart m hw hu
  refine ⟨d,hd,?_⟩
  rw [h,e,pow_succ d (m+1)]
  ring

theorem tangent (m : ℕ) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) (ht : 0 ≤ t) :
    t*w-t^(m+2) ≤ feedback m w := by
  obtain ⟨d,hd,e,h⟩ := Pair.chart m hw hu
  have z := power (m+1) ht hd.1
  rw [Nat.cast_succ] at z
  rw [h,e]
  linarith only [z]

theorem combine (m : ℕ) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2)
    (hp : p ≤ 1) (ht : 0 ≤ t) (hx : x ≤ v)
    (hs : p*(x-u) ≤ (1-p)*t*(v-x))
    (hc : mix p A B+(1-p)*(x+(v-x)*t^(m+2)) ≤ C) :
    x*req p w (feedback m w)-C ≤ mix p (u*w-A) (v*feedback m w-B) := by
  have e := mul_le_mul_of_nonneg_right hs hw
  have a := mul_le_mul_of_nonneg_left (tangent m hw hu ht)
    (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx))
  unfold req mix at *
  linarith only [a,e,hc]

theorem slope {p t u v : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (ht : 0 ≤ t)
    (h : u ≤ v) : ∃ x, u ≤ x ∧ x ≤ v ∧ p*(x-u) = (1-p)*t*(v-x) := by
  let f (x : ℝ) := p*(x-u)-(1-p)*t*(v-x)
  have hc : Continuous f := by unfold f; fun_prop
  have hl : f u ≤ 0 := by
    simp only [f, sub_self, mul_zero,zero_sub,neg_nonpos]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) ht) (sub_nonneg.mpr h)
  have hr : 0 ≤ f v := by
    simp only [f,sub_self,mul_zero,sub_zero]
    exact mul_nonneg hp (sub_nonneg.mpr h)
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc h hc.continuousOn (show (0:ℝ) ∈ Icc (f u) (f v)
    from ⟨hl,hr⟩)
  exact ⟨x,hx.1,hx.2,sub_eq_zero.mp e⟩

theorem tight (m : ℕ) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2)
    (hp : 0 ≤ p) (hq : p ≤ 1) (h : u ≤ v) (A B : ℝ) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ x ∈ Icc u v, p*(x-u) = (1-p)*t*(v-x) ∧
    mix p (u*w-A) (v*feedback m w-B) =
      x*req p w (feedback m w) - (mix p A B + (1-p)*(x+(v-x)*t^(m+2))) := by
  obtain ⟨t,ht,e⟩ := contact m hw hu
  obtain ⟨x,l,r,hx⟩ := slope hp hq ht.1 h
  refine ⟨t,ht,x,⟨l,r⟩,hx,?_⟩
  rw [e]
  unfold req mix
  linarith only [congrArg (fun z => z*w) hx]

theorem opposite (m : ℕ) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2)
    (hp : 0 ≤ p) (hq : p ≤ 1) (h : v ≤ u) (A B : ℝ) :
    let y := req p w (feedback m w)
    mix p (u*w-A) (v*feedback m w-B) ≤ max (u*y-A) (v*y-(B+v)) := by
  dsimp only
  have e := Pair.jump hw hu
  have a := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq))
    (mul_nonneg (sub_nonneg.mpr h) e)
  let y := req p w (feedback m w)
  apply le_trans (b := mix p (u*y-A) (v*y-(B+v)))
  · unfold y req mix
    linarith only [a]
  · have e' := mix_mono hp hq (le_max_left (u*y-A) (v*y-(B+v)))
      (le_max_right (u*y-A) (v*y-(B+v)))
    exact e'.trans (le_of_eq (by unfold mix; ring))

end
end Prophet58.Polar
