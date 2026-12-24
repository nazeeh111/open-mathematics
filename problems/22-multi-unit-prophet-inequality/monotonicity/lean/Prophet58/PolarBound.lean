import Prophet58.PolarSlope
import Prophet58.PolarOrder

/-! The forward rule applies to every incoming mass. It proves
minorization even if the coefficients were rounded outwards. -/

namespace Prophet58.Polar
noncomputable section
open Set Gate

variable {m j b : ℕ} {t p cap u v x y w A B C : ℝ}

theorem Below.step (h : Below m cap j (b+1) u A) (g : Below m cap (j+1) b v B)
    (hp : 0 ≤ p) (hc : p ≤ cap) (pc : cap ≤ 1) (ht : 0 ≤ t)
    (hl : 0 ≤ x) (hx : x ≤ v) (hs : p*(x-u) ≤ (1-p)*t*(v-x))
    (ha : mix p A B+(1-p)*(x+(v-x)*t^(m+2)) ≤ C) :
    Below m cap (j+1) (b+1) x C := by
  have hq := hc.trans pc
  have hq' := sub_nonneg.mpr hq
  have hm : 0 ≤ mix p A B :=
    add_nonneg (mul_nonneg hp h.base) (mul_nonneg hq' g.base)
  have l : (1-p)*x ≤ C := by
    apply le_trans _ ha
    exact le_add_of_nonneg_of_le hm (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) (pow_nonneg ht _))) hq')
  refine ⟨hl,hx.trans g.right,(mul_nonneg hq' hl).trans l,?_⟩
  intro y _ hu
  rcases lt_or_ge y (1-p) with hy | hy
  · refine ⟨0,.clip j b hp hc hy,?_⟩
    linarith only [l,mul_le_mul_of_nonneg_left hy.le hl]
  obtain ⟨w,hw,hw',e⟩ := incoming_mass m hy hu
  obtain ⟨zl,zr⟩ := pass m hw hw'
  obtain ⟨l,h1,a⟩ := h.bound w hw hw'
  obtain ⟨r,h2,d⟩ := g.bound _ zl zr
  rw [e]
  exact ⟨_,.node hp hc hw hw' h1 h2,
    (combine m hw hw' hq ht hx hs ha).trans (mix_mono hp hq a d)⟩

/-- Exact line system. The last constructor requires exact equality
of slopes and specifies the intercept, with no rounding. -/
inductive Line (m : ℕ) (cap : ℝ) : ℕ → ℕ → ℝ → ℝ → Prop where
  | zero (j b : ℕ) : Line m cap j b 0 0
  | last (j : ℕ) : Line m cap (j+1) 0 1 0
  | keep {j b : ℕ} {x C : ℝ} (h : Line m cap j b x C) : Line m cap (j+1) b x C
  | reject {j b : ℕ} {x C : ℝ} (h : Line m cap (j+1) b x C) :
      Line m cap (j+1) (b+1) x (C+x)
  | step {j b : ℕ} {u v A B p t x : ℝ}
      (h : Line m cap j (b+1) u A) (g : Line m cap (j+1) b v B)
      (hp : 0 ≤ p) (hc : p ≤ cap) (ht : t ∈ Icc (0:ℝ) 1)
      (hx : x ∈ Icc u v) (hs : p*(x-u) = (1-p)*t*(v-x)) :
      Line m cap (j+1) (b+1) x (mix p A B+(1-p)*(x+(v-x)*t^(m+2)))

theorem Line.minorant (hc : 0 ≤ cap) (pc : cap ≤ 1) (h : Line m cap j b x C) :
    Below m cap j b x C := by
  induction h with
  | zero => exact Below.zero _ _ _ hc pc
  | last => exact Below.last _ _ _
  | keep _ ih => exact ih.inherit_left hc pc
  | reject _ ih => exact ih.inherit_right hc
  | step _ _ hp hpc ht hx hs ih ir =>
    exact ih.step ir hp hpc pc ht.1 (ih.left.trans hx.1) hx.2 hs.le le_rfl

end
end Prophet58.Polar
