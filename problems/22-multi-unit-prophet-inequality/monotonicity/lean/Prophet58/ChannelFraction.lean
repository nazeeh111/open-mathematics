import Prophet58.ChannelCurve
import Mathlib.Tactic.FieldSimp

/-! A convex numerator at two abscissae suffices to bound the
quotient by the square at every intermediate abscissa. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1200000

variable {v : Profile} {x y z h h₀ h₁ c a b d f : ℝ}

theorem Bent.mono (hv : Bent v) (hy : 0 ≤ y) (hz : y ≤ z) :
    heightAt v (x-y)+y*slopeAt v x ≤ heightAt v (x-z)+z*slopeAt v x := by
  have l : slopeAt v (x-y) ≤ slopeAt v x := by
    rcases hy.eq_or_lt with t|t
    · rw [← t,sub_zero]
    apply le_of_mul_le_mul_left _ t
    linarith only [hv.support (x-y) x,hv.support x (x-y)]
  linarith only [hv.support (x-y) (x-z), mul_nonneg (sub_nonneg.mpr hz)
    (sub_nonneg.mpr l)]

/-- Avoid division by a zero-length interval. -/
theorem segment {u v y : ℝ} (l : u ≤ y) (r : y ≤ v) :
    ∃ t ∈ Icc (0:ℝ) 1, y=(1-t)*u+t*v := by
  rcases (l.trans r).eq_or_lt with e|e
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith only [e,l,r]⟩
  have h := sub_pos.mpr e
  refine ⟨(y-u)/(v-u),⟨div_nonneg (sub_nonneg.mpr l) h.le,
    (div_le_one h).mpr (sub_le_sub_right r _)⟩,?_⟩
  field_simp
  ring

theorem Bent.chord (hv : Bent v) (u w : ℝ) (h : a ∈ Icc (0:ℝ) 1) :
    heightAt v ((1-a)*u+a*w) ≤ (1-a)*heightAt v u+a*heightAt v w := by
  have q := mul_le_mul_of_nonneg_left (hv.support ((1-a)*u+a*w) u) (sub_nonneg.mpr h.2)
  have r := mul_le_mul_of_nonneg_left (hv.support ((1-a)*u+a*w) w) h.1
  linarith only [q,r]

theorem Bent.defect_chord (hv : Bent v) (x u w : ℝ) (h : a ∈ Icc (0:ℝ) 1) :
    heightAt v (x-((1-a)*u+a*w)) + ((1-a)*u+a*w)*slopeAt v x - heightAt v x ≤
      (1-a)*(heightAt v (x-u)+u*slopeAt v x-heightAt v x) +
        a*(heightAt v (x-w)+w*slopeAt v x-heightAt v x) := by
  rw [show x-((1-a)*u+a*w)=(1-a)*(x-u)+a*(x-w) by ring]
  linarith only [hv.chord (x-u) (x-w) h]

def inflation (u w : ℝ) := 1 + (w^2-u^2)^2/(16*u^2*w^2)

theorem inflation_pos (u w : ℝ) : 0 < inflation u w :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg _) (by positivity))

theorem dominates (p : 0 < h₀) (q : 0 < h₁) :
    (h₁+h₀)^2 ≤ 4*h₀*h₁*inflation h₀ h₁ := by
  have e : 4*h₀*h₁*inflation h₀ h₁ - (h₁+h₀)^2 =
      (h₁-h₀)^4/(4*h₀*h₁) := by
    unfold inflation
    field_simp
    ring
  apply sub_nonneg.mp
  rw [e]
  positivity

theorem over_square (p : 0 < h₀) (q : 0 < h₁) (e : h = (1-a)*h₀+a*h₁) :
    (1-a)*h₀^2+a*h₁^2 ≤ h^2*inflation h₀ h₁ := by
  have w : (1-a)*h₀^2+a*h₁^2 = (h₁+h₀)*h - h₀*h₁ := by rw [e];ring
  rw [w]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*h₀*h₁)
  linarith only [sq_nonneg ((h₁+h₀)*h-2*h₀*h₁),
    mul_le_mul_of_nonneg_left (dominates p q) (sq_nonneg h)]

theorem inverse_square {l u : ℝ} (p : 0 < h₀) (q : 0 < h₁)
    (e : u*h₀^2=1) (f : l*h₁^2=1) :
    inflation h₀ h₁ = 1+(u-l)^2/(16*l*u) := by
  have r : u=1/h₀^2 := (eq_div_iff (by positivity)).mpr e
  have t : l=1/h₁^2 := (eq_div_iff (by positivity)).mpr f
  rw [r,t,inflation]
  field_simp
  ring

theorem squeeze (hv : Bent v) (hx : 0 ≤ x) (hc : 0 ≤ c) (_hf : 0 ≤ f)
    (p : 0 < h₀) (q : 0 < h₁) (l : h₀ ≤ h) (u : h ≤ h₁)
    (hz : z ∈ Icc (0:ℝ) (h*f))
    (ha : inflation h₀ h₁ * x *
      (heightAt v (y-h₀*f)+h₀*f*slopeAt v y-heightAt v y) ≤ h₀^2*c)
    (hb : inflation h₀ h₁ * x *
      (heightAt v (y-h₁*f)+h₁*f*slopeAt v y-heightAt v y) ≤ h₁^2*c) :
    x*(heightAt v (y-z)+z*slopeAt v y-heightAt v y) ≤ h^2*c := by
  obtain ⟨t,ht,e⟩ := segment l u
  have r := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)
  have s := mul_le_mul_of_nonneg_left hb ht.1
  have b := hv.defect_chord y (h₀*f) (h₁*f) ht
  rw [show (1-t)*(h₀*f)+t*(h₁*f)=h*f by rw [e];ring] at b
  have w := inflation_pos h₀ h₁
  have i := mul_le_mul_of_nonneg_left b (mul_nonneg w.le hx)
  have j := mul_le_mul_of_nonneg_right (over_square p q e) hc
  have m := mul_le_mul_of_nonneg_left (hv.mono (x:=y) hz.1 hz.2)
    (mul_nonneg w.le hx)
  apply le_of_mul_le_mul_left _ w
  linarith only [i,j,m,r,s]

end
end Prophet58.Channel
