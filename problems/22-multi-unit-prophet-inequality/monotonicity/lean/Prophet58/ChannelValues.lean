import Prophet58.ChannelOutside
import Prophet58.ChannelPrices
import Prophet58.ChannelFraction

/-! Time interpolation commutes with evaluation of the space spline
and with taking its remainder above a supporting line. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1200000

theorem height_mono {v w : Profile} (h : ∀ i, v i ≤ w i) (x : ℝ) :
    heightAt v x ≤ heightAt w x := by
  obtain ⟨i,t,ht,rfl⟩ := located x
  rw [(on_cell v i ht).1,(on_cell w i ht).1]
  exact quad_mono ht
    (div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num))
    (h _) (div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num))

theorem height_aff (v w : Profile) (a b c x : ℝ) :
    heightAt (fun i => a*v i + b*w i + c) x =
      a*heightAt v x + b*heightAt w x + c := by
  simp only [heightAt,piece,quad]
  ring

theorem height_le {v w z : Profile} {a b : ℝ}
    (h : ∀ i, a*v i + z i + b ≤ w i) (x : ℝ) :
    a*heightAt v x + heightAt z x + b ≤ heightAt w x := by
  have r : ∀ i, a*v i + 1*z i + b ≤ w i := by simpa only [one_mul] using h
  have d := height_mono r x
  rw [height_aff,one_mul] at d
  exact d

theorem quad_const_le {a b c p t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : p ≤ a) (hb : p ≤ b) (hc : p ≤ c) : p ≤ quad a b c t := by
  exact (quad_constant p t).symm.le.trans (quad_mono ht ha hb hc)

def bezier (a b c : Profile) (t : ℝ) : Profile :=
  fun i => quad (a i) (b i) (c i) t

def dash (a b c : Profile) (v t : ℝ) : Profile :=
  fun i => v*((1-t)*(b i-a i)+t*(c i-b i))

theorem bezier_H (a b c : Profile) (t x : ℝ) :
    heightAt (bezier a b c t) x =
      quad (heightAt a x) (heightAt b x) (heightAt c x) t := by
  simp only [heightAt,piece,bezier,quad]
  ring

theorem bezier_Q (a b c : Profile) (t x z : ℝ) :
    remainder (bezier a b c t) x z =
      quad (remainder a x z) (remainder b x z) (remainder c x z) t := by
  simp only [remainder,bezier_H,slopeAt,grad,inc,bezier,quad]
  ring

theorem dash_H (a b c : Profile) (v t x : ℝ) :
    heightAt (dash a b c v t) x =
      v*((1-t)*(heightAt b x-heightAt a x)+t*(heightAt c x-heightAt b x)) := by
  simp only [heightAt,piece,dash,quad]
  ring

theorem dash_pos {a b c : Profile} (h : ∀ i, a i ≤ b i ∧ b i ≤ c i)
    {v t : ℝ} (hv : 0 ≤ v) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    0 ≤ heightAt (dash a b c v t) x := by
  rw [dash_H]
  exact mul_nonneg hv (add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2)
      (sub_nonneg.mpr (height_mono (fun i => (h i).1) x)))
    (mul_nonneg ht.1 (sub_nonneg.mpr (height_mono (fun i => (h i).2) x))))

theorem bezier_bent {a b c : Profile} {t : ℝ}
    (p : Bent a) (q : Bent b) (r : Bent c) (ht : t ∈ Icc (0:ℝ) 1) :
    Bent (bezier a b c t) := by
  have e (i : ℤ) : inc (bezier a b c t) i = quad (inc a i) (inc b i) (inc c i) t := by
    simp only [inc,bezier,quad]
    ring
  intro i
  rw [e,e]
  exact quad_mono ht (p i) (q i) (r i)

namespace Band

def atTime (b : Band) (s : Slab) :=
  bezier (b.profile s.a) (b.profile s.b) (b.profile s.c)
def speedTime (b : Band) (s : Slab) :=
  dash (b.profile s.a) (b.profile s.b) (b.profile s.c) (2*(T:ℝ)/s.width)

end Band
end
end Prophet58.Channel
