import Prophet58.PolarCharge
import Prophet58.PolarSlope

/-! Exact generation of the charged affine functions. -/
namespace Prophet58.Polar.Charge
noncomputable section
open Set

variable {m j b : ℕ} {t p cap u v x y z w A B C : ℝ} {G : Charge cap}

inductive Bid (G : Charge cap) (m : ℕ) : ℕ → ℕ → ℝ → ℝ → Prop where
  | zero (j b : ℕ) : Bid G m j b 0 0
  | last (j : ℕ) : Bid G m (j+1) 0 1 0
  | keep {j b : ℕ} {x C : ℝ} (h : Bid G m j b x C) : Bid G m (j+1) b x C
  | reject {j b : ℕ} {x C : ℝ} (h : Bid G m (j+1) b x C) :
      Bid G m (j+1) (b+1) x (C+x)
  | step {j b : ℕ} {u v A B p t x : ℝ}
      (h : Bid G m j (b+1) u A) (g : Bid G m (j+1) b v B)
      (hp : 0 ≤ p) (hc : p ≤ cap) (ht : t ∈ Icc (0:ℝ) 1)
      (hx : x ∈ Icc u v) (hs : p*(x-u) = (1-p)*t*(v-x)) :
      Bid G m (j+1) (b+1) x (mix p A B+(1-p)*(x+(v-x)*t^(m+2))+G.price p)

structure Minor (G : Charge cap) (m j b : ℕ) (x C : ℝ) : Prop where
  left : 0 ≤ x
  right : x ≤ 1
  base : 0 ≤ C
  below : ∀ y, 0 ≤ y → y ≤ (m:ℝ)+2 → ∃ z, G.Net m j b y z ∧ x*y-C ≤ z

theorem Minor.step (h : G.Minor m j (b+1) u A) (g : G.Minor m (j+1) b v B)
    (hp : 0 ≤ p) (hc : p ≤ cap) (pc : cap ≤ 1) (ht : 0 ≤ t)
    (hl : 0 ≤ x) (hx : x ≤ v) (hs : p*(x-u) ≤ (1-p)*t*(v-x))
    (ha : mix p A B+(1-p)*(x+(v-x)*t^(m+2))+G.price p ≤ C) :
    G.Minor m (j+1) (b+1) x C := by
  have hq := hc.trans pc
  have hq' := sub_nonneg.mpr hq
  have hm : 0 ≤ mix p A B :=
    add_nonneg (mul_nonneg hp h.base) (mul_nonneg hq' g.base)
  have l : (1-p)*x ≤ C := by
    refine le_trans ?_ ((le_add_of_nonneg_right (G.nonneg p hp hc)).trans ha)
    exact le_add_of_nonneg_of_le hm (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) (pow_nonneg ht _))) hq')
  refine ⟨hl,hx.trans g.right,(mul_nonneg hq' hl).trans l,?_⟩
  intro y _ hu
  rcases lt_or_ge y (1-p) with hy | hy
  · refine ⟨0,.stop _ _ _,?_⟩
    linarith only [l,mul_le_mul_of_nonneg_left hy.le hl]
  obtain ⟨w,hw,hw',e⟩ := incoming_mass m hy hu
  obtain ⟨zl,zr⟩ := pass m hw hw'
  obtain ⟨l,h1,a⟩ := h.below w hw hw'
  obtain ⟨r,h2,d⟩ := g.below _ zl zr
  have hh := (combine m hw hw' hq ht hx hs (le_sub_iff_add_le.mpr ha)).trans
    (mix_mono hp hq a d)
  rw [e]
  exact ⟨_,.step hp hc hw hw' h1 h2,by linarith only [hh]⟩

theorem Bid.minorant (hc : 0 ≤ cap) (pc : cap ≤ 1) (h : G.Bid m j b x C) :
    G.Minor m j b x C := by
  induction h with
  | zero => exact ⟨le_rfl,zero_le_one,le_rfl,fun y _ _ => ⟨0,.stop _ _ _,by simp⟩⟩
  | last => exact ⟨zero_le_one,le_rfl,le_rfl,fun y _ _ => ⟨y,.last _ _,by simp⟩⟩
  | keep _ ih =>
    refine ⟨ih.left,ih.right,ih.base,?_⟩
    intro y hy hu
    obtain ⟨z,hz,e⟩ := ih.below y hy hu
    exact ⟨z,hz.expand,e⟩
  | @reject j b x C _ ih =>
    refine ⟨ih.left,ih.right,add_nonneg ih.base ih.left,?_⟩
    intro y _ hu
    rcases lt_or_ge y 1 with hy|hy
    · refine ⟨0,.stop _ _ _,?_⟩
      linarith only [ih.base,mul_le_of_le_one_right ih.left hy.le]
    obtain ⟨z,hz,e⟩ := ih.below (y-1) (sub_nonneg.mpr hy) (by linarith only [hu])
    exact ⟨z,hz.shifted hc hu hy,by linarith only [e]⟩
  | step _ _ hp hpc ht hx hs ih ir =>
    exact ih.step ir hp hpc pc ht.1 (ih.left.trans hx.1) hx.2 hs.le le_rfl

theorem Net.represented (pc : cap ≤ 1) (h : G.Net m j b y z) :
    ∃ x C, G.Bid m j b x C ∧ z ≤ x*y-C := by
  induction h with
  | stop => exact ⟨0,0,.zero _ _,by simp⟩
  | last => exact ⟨1,0,.last _,by simp⟩
  | @step j b p w l r hp hc hw hu _ _ ih ir =>
    obtain ⟨u,A,hl,el⟩ := ih
    obtain ⟨v,B,hr,er⟩ := ir
    have hq := hc.trans pc
    have a := mix_mono hp hq el er
    rcases le_total u v with h | h
    · obtain ⟨t,ht,x,hx,hs,e⟩ := tight m hw hu hp hq h A B
      exact ⟨_,_,.step hl hr hp hc ht hx hs,by linarith only [a,e]⟩
    · have d := ((sub_le_self _ (G.nonneg p hp hc)).trans a).trans (opposite m hw hu hp hq h A B)
      rcases le_max_iff.mp d with d | d
      · exact ⟨_,_,.keep hl,d⟩
      · exact ⟨_,_,.reject hr,d⟩

end
end Prophet58.Polar.Charge
