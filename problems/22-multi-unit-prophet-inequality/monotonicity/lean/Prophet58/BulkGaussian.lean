import Prophet58.BulkNormal
import Prophet58.BulkProfile

/-! Concavity of a parametrized Gaussian curve. The inverse coordinate
is only used to locate points. All differentiation is in the original
parameter, including the quadratic tangent estimate. -/
namespace Prophet58.Bulk.Normal
noncomputable section
open Real Set

variable {a b u v z : ℝ}

theorem order {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (h : a ≤ b)
    (n : ∀ t ∈ Icc a b, 0 ≤ g t) : f a ≤ f b := by
  have m : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (d t).continuousAt.continuousWithinAt
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(d t).deriv]
    exact n t (interior_subset ht)
  exact m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem lip (ha : -4 ≤ a) (hb : b ≤ 4) (h : a ≤ b) :
    height b-height a ≤ 4*(point b-point a) ∧
    height a-height b ≤ 4*(point b-point a) := by
  have d (t : ℝ) : HasDerivAt (fun x => 4*point x-height x)
      ((4+t)*height t) t := by
    convert ((point_deriv t).const_mul 4).sub (height_deriv t) using 1
    ring
  have e (t : ℝ) : HasDerivAt (fun x => 4*point x+height x)
      ((4-t)*height t) t := by
    convert ((point_deriv t).const_mul 4).add (height_deriv t) using 1
    ring
  have s := order d h (fun t ht => mul_nonneg
    (show 0 ≤ 4+t by linarith only [ha,ht.1]) (height_pos t).le)
  have r := order e h (fun t ht => mul_nonneg
    (sub_nonneg.mpr (ht.2.trans hb)) (height_pos t).le)
  constructor <;>linarith only [s,r]

theorem point_growth (h : u ≤ v) (q : ∀ t ∈ Icc u v, height t ≤ b) :
    point v - point u ≤ b*(v-u) := by
  have d (t : ℝ) : HasDerivAt (fun x => b*x-point x) (b-height t) t := by
    simpa using ((hasDerivAt_id' t).const_mul b).sub (point_deriv t)
  have r := order d h (fun t ht => sub_nonneg.mpr (q t ht))
  linarith only [r]

def tangent (b z t : ℝ) :=
  2*b*(height t+z*(point t-point z))+(point t-point z)^2

theorem tangent_deriv (b z t : ℝ) :
    HasDerivAt (tangent b z)
      (2*height t*((point t-point z)-b*(t-z))) t := by
  have e := (point_deriv t).sub_const (point z)
  convert (((height_deriv t).add (e.const_mul z)).const_mul (2*b)).add
    (e.pow 2) using 1
  norm_num
  ring

theorem support (q : ∀ t ∈ Icc u v, height t ≤ b) (hz : z ∈ Icc u v)
    {s : ℝ} (hs : s ∈ Icc u v) :
    tangent b z s ≤ tangent b z z := by
  rcases le_total s z with h|h
  · apply order (tangent_deriv b z) h
    intro t ht
    have e := point_growth ht.2 (fun x hx => q x
      ⟨hs.1.trans (ht.1.trans hx.1),hx.2.trans hz.2⟩)
    exact mul_nonneg (mul_nonneg (by norm_num) (height_pos _).le)
      (by linarith only [e])
  have d (t : ℝ) := (tangent_deriv b z t).neg
  have e := order d h (fun t ht => by
    have w := point_growth ht.1 (fun x hx => q x
      ⟨hz.1.trans hx.1,hx.2.trans (ht.2.trans hs.2)⟩)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (height_pos _).le) (sub_nonpos.mpr w)))
  exact neg_le_neg_iff.mp e

theorem chord (q : ∀ t ∈ Icc u v, height t ≤ b)
    (hu : u ≤ v) {p : ℝ} (hp : 0 ≤ p) (hb : p ≤ 1)
    (e : point z=mix p (point u) (point v)) :
    p*(1-p)*(point v-point u)^2 ≤
      2*b*(height z-mix p (height u) (height v)) := by
  have hz : z ∈ Icc u v := by
    have h := point_strict.monotone hu
    have t := mix_mono hp hb (le_refl (point u)) h
    have r := mix_mono hp hb h (le_refl (point v))
    rw [common_mix,← e] at t r
    exact ⟨point_strict.le_iff_le.mp t,point_strict.le_iff_le.mp r⟩
  have a := mix_mono hp hb (support q hz (left_mem_Icc.mpr hu))
    (support q hz (right_mem_Icc.mpr hu))
  rw [common_mix] at a
  unfold tangent at a
  rw [e] at a
  unfold mix at *
  linarith only [a]

def gaussian (x : ℝ) := height (inverse x)

theorem profile : Profile gaussian where
  range := fun _ _ => ⟨height_pos _,height_bound _⟩
  curve := by
    intro p x y hp hb hx hy h
    obtain ⟨hx',vx⟩ := represent hx (h.trans hy)
    obtain ⟨hy',vy⟩ := represent (hx.trans h) hy
    have hxy := point_strict.le_iff_le.mp (show point (inverse x) ≤ point (inverse y)
      by rw [vx,vy];exact h)
    have r := mix_mono hp hb hx (hx.trans h)
    have s := mix_mono hp hb (h.trans hy) hy
    rw [common_mix] at r s
    have hz := (represent r s).2
    obtain ⟨w,hw,q⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy)
      height_cont.continuousOn
    refine ⟨height w,height_pos _,height_bound _,?_,?_,?_⟩
    · have l := (lip hx'.1 (hw.2.trans hy'.2) hw.1).1
      have g := point_strict.monotone hw.2
      rw [vx] at l
      rw [vy] at g
      unfold gaussian
      linarith only [l,g]
    · have l := (lip (hx'.1.trans hw.1) hy'.2 hw.2).2
      have g := point_strict.monotone hw.1
      rw [vy] at l
      rw [vx] at g
      unfold gaussian
      linarith only [l,g]
    have d := chord (b := height w) (z := inverse (mix p x y)) (fun _ ht => q ht)
      hxy hp hb (by rw [vx,vy];exact hz)
    rw [vx,vy] at d
    exact d

end
end Prophet58.Bulk.Normal
