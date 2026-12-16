import Prophet58.AffineJump

/-! Replace a continuum of choices by endpoint tests. Neither the
fee schedule nor the heights in adjacent columns have to be convex. -/
namespace Prophet58.Affine
noncomputable section
open Set

variable {D E : Samples} {x c v w a p q C G : ℝ}

def stencil (D E : Samples) (x c v w C : ℝ) :=
  ∀ (l : Line D) (t : Line E),
    w*l.eval (x-v)+v*(t.eval (x-1+w)-C) ≤ (v+w)*c

def test (D E : Samples) (x c G a p C : ℝ) :=
  ∀ (l : Line D) (t : Line E),
    (1-a)*(t.eval (x-1)-c-C + p*G*(t.s-l.s)) ≤ p*(c-l.eval x)

theorem shorten {v₀ w₀ r H Y : ℝ}
    (v0 : 0 < v₀) (w0 : 0 < w₀) (hv : v₀ ≤ v) (hw : w₀ ≤ w)
    (h : H ≤ 0) (y : 0 ≤ Y) (pass : v*(H+w*r) ≤ w*Y) :
    v₀*(H+w₀*r) ≤ w₀*Y := by
  have pv := v0.trans_le hv
  have pw := w0.trans_le hw
  have i := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg pv.le v0.le) (sub_nonneg.mpr hw)) h
  have j := mul_nonneg (mul_nonneg (mul_nonneg pw.le w0.le)
    (sub_nonneg.mpr hv)) y
  have k := mul_le_mul_of_nonneg_left pass (mul_pos v0 w0).le
  apply le_of_mul_le_mul_left _ (mul_pos pv pw)
  linarith only [i,j,k]

theorem stencil.tested (base : baseline D E) (hx : D.atMost x c)
    (pass : stencil D E x c v w C) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (ha : a < 1) (hp : 0 < p)
    (hv : (1-a)*G ≤ v) (hw : p*G ≤ w) :
    test D E x c G a p C := by
  intro l t
  have h : t.eval (x-1)-c-C ≤ 0 := by linarith only [base hx t,hC]
  have y : 0 ≤ c-l.eval x := sub_nonneg.mpr (l.valid hx)
  rcases hG.eq_or_lt with e|g
  · rw [← e,mul_zero,zero_mul,add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) h).trans
      (mul_nonneg hp.le y)
  have k : v*(t.eval (x-1)-c-C+w*(t.s-l.s)) ≤ w*(c-l.eval x) := by
    have u := pass l t
    unfold Line.eval at u ⊢
    linarith only [u]
  have k' := shorten (mul_pos (sub_pos.mpr ha) g) (mul_pos hp g) hv hw h y k
  apply le_of_mul_le_mul_left _ g
  linarith only [k']

theorem initial_test (base : baseline D E) (hx : D.atMost x c) (ha : a ≤ 1) :
    test D E x c G a 0 0 := by
  intro l t
  simp only [zero_mul,add_zero,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr (base hx t))

theorem interpolate_test {r t L R : ℝ}
    (lo : test D E x c G a p L) (hi : test D E x c G a q R)
    (ht : t ∈ Icc (0:ℝ) 1) (hr : r=mix t p q) (hC : mix t L R ≤ C) (ha : a ≤ 1) :
    test D E x c G a r C := by
  intro l u
  have h := mix_mono ht.1 ht.2 (lo l u) (hi l u)
  have j := mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr ha)
  rw [hr]
  unfold mix at h j ⊢
  linarith only [h,j]

theorem lower_coefficient (hx : D.atMost x c) (f : test D E x c G a p C)
    (ha : a < 1) (hp : 0 ≤ p) (hp' : p ≤ 1) (h : a ≤ p) :
    test D E x c G p p C := by
  intro l t
  have k := mul_le_mul_of_nonneg_left (f l t) (sub_nonneg.mpr hp')
  have j := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hp)
    (show 0 ≤ c-l.eval x from sub_nonneg.mpr (l.valid hx))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  linarith only [k,j]

theorem test.holds (pass : test D E x c G p p C) (l : Line D) (t : Line E) :
    mix p (l.eval (x-(1-p)*G)) (t.eval (x-1+p*G)) ≤ c+(1-p)*C := by
  have h := pass l t
  unfold mix
  unfold Line.eval at h ⊢
  linarith only [h]

theorem one_knot (base : baseline D E) (hx : D.atMost x c)
    (pass : test D E x c G a q 0) (ha : a < 1)
    (hp : 0 < p) (hp' : p ≤ 1) (hl : a ≤ p) (hu : p ≤ q) :
    test D E x c G p p 0 := by
  have q0 := hp.trans_le hu
  have ht : p/q ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hp.le q0.le,(div_le_one q0).mpr hu⟩
  have e : p = mix (p/q) q 0 := by simp [mix,div_mul_cancel₀ _ q0.ne']
  have u := interpolate_test pass (initial_test base hx ha.le) ht e
    (show mix (p/q) 0 0 ≤ 0 by simp [mix]) ha.le
  exact lower_coefficient hx u ha hp.le hp' hl

end
end Prophet58.Affine
