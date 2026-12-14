import Prophet58.Tree
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp

/-! Convex length comparisons and the reduction from any active cutoff
between two knots to at least one witnessing knot. -/

namespace Prophet58
noncomputable section

variable {U V : ℝ → ℝ}

theorem interpolate (h : ConvexOn ℝ Set.univ U) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : ℝ) :
    U (mix t x y) ≤ mix t (U x) (U y) := by
  have H := h.2 (Set.mem_univ x) (Set.mem_univ y) ht
    (sub_nonneg.mpr ht') (show t + (1-t) = 1 by ring)
  simpa only [smul_eq_mul,mix] using H

/-- The chord comparison with its denominator cleared. -/
theorem chord (h : ConvexOn ℝ Set.univ U) (x j : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    b*U (x+a*j) ≤ a*U (x+b*j) + (b-a)*U x := by
  have hq := interpolate h (div_nonneg ha hb.le)
    ((div_le_one hb).mpr hab) (x+b*j) x
  rw [show mix (a/b) (x+b*j) x = x+a*j by unfold mix; field_simp; ring] at hq
  refine (mul_le_mul_of_nonneg_left hq hb.le).trans (le_of_eq ?_)
  unfold mix
  field_simp

theorem up_shift (h : ConvexOn ℝ Set.univ U) (x : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    b*(U (x+a) - U x) ≤ a*(U (x+b) - U x) := by
  have t := chord h x 1 ha hb hab
  simp only [mul_one] at t
  linarith only [t]

theorem down_shift (h : ConvexOn ℝ Set.univ U) (x : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    a*(U x - U (x-b)) ≤ b*(U x - U (x-a)) := by
  have t := chord h x (-1) ha hb hab
  rw [show x+a*(-1) = x-a by ring,show x+b*(-1) = x-b by ring] at t
  linarith only [t]

/-- A free selection probability implies all smaller free probabilities. -/
theorem free_interval (h : ConvexOn ℝ Set.univ V) (w g c : ℝ) {p q : ℝ}
    (hp : p < 1) (hq : q ≤ p)
    (hfree : mix p (V w) c ≤ V (w+(1-p)*g)) :
    mix q (V w) c ≤ V (w+(1-q)*g) := by
  have ha := sub_pos.mpr hp
  have hb := sub_pos.mpr (lt_of_le_of_lt hq hp)
  have t := chord h w g ha.le hb (sub_le_sub_left hq 1)
  replace hfree := mul_le_mul_of_nonneg_left hfree hb.le
  apply le_of_mul_le_mul_left _ ha
  unfold mix at *
  linarith only [hfree,t]

def excess (V U : ℝ → ℝ) (y v w c : ℝ) : ℝ :=
  v * (U (y-1+w) - V y - c) - w * (V y - V (y-v))

theorem excess_iff (y v w c : ℝ) :
    0 ≤ excess V U y v w c ↔
    (v+w)*V y ≤ w*V (y-v) + v*(U (y-1+w)-c) := by
  unfold excess
  constructor <;> intro h <;> linarith only [h]

/-- Both shifts may increase. The fee need not be a convex function. -/
theorem widen (hv : ConvexOn ℝ Set.univ V) (hu : ConvexOn ℝ Set.univ U)
    {y v w v' w' c : ℝ} (vpos : 0 < v) (wpos : 0 < w)
    (hv' : v ≤ v') (hw' : w ≤ w') (base : U (y-1) ≤ V y + c)
    (hit : 0 ≤ excess V U y v w c) :
    0 ≤ excess V U y v' w' c := by
  have vp' := lt_of_lt_of_le vpos hv'
  have wp' := lt_of_lt_of_le wpos hw'
  have left := down_shift hv y vpos.le vp' hv'
  have right := up_shift hu (y-1) wpos.le wp' hw'
  have hl : 0 ≤ excess V U y v' w c := by
    apply nonneg_of_mul_nonneg_right _ vpos
    have k := mul_le_mul_of_nonneg_left left wpos.le
    have d := mul_nonneg vp'.le hit
    unfold excess at *
    linarith only [k,d]
  apply nonneg_of_mul_nonneg_right _ wpos
  have k := mul_le_mul_of_nonneg_left right vp'.le
  have d := mul_nonneg wp'.le hl
  have e := mul_le_mul_of_nonneg_left base (mul_nonneg vp'.le (sub_nonneg.mpr hw'))
  unfold excess at *
  linarith only [k,d,e]

theorem some_nonneg {x y t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : 0 ≤ mix t x y) : 0 ≤ x ∨ 0 ≤ y := by
  rcases le_total x y with hxy | hyx
  · right
    exact (h.trans (mix_mono ht ht' hxy le_rfl)).trans
      (le_of_eq (by unfold mix; ring))
  · left
    exact (h.trans (mix_mono ht ht' le_rfl hyx)).trans
      (le_of_eq (by unfold mix; ring))

/-- With the left displacement fixed the excess is convex in
the right displacement and affine in the fee. -/
theorem knot_endpoints (hu : ConvexOn ℝ Set.univ U)
    {y v w₀ w₁ c₀ c₁ t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hit : 0 ≤ excess V U y v (mix t w₀ w₁) (mix t c₀ c₁)) :
    0 ≤ excess V U y v w₀ c₀ ∨ 0 ≤ excess V U y v w₁ c₁ := by
  have h := interpolate hu ht ht' (y-1+w₀) (y-1+w₁)
  rw [show mix t (y-1+w₀) (y-1+w₁) = y-1+mix t w₀ w₁ by unfold mix; ring] at h
  have e := mul_le_mul_of_nonneg_left h hv
  apply some_nonneg ht ht'
  unfold mix excess at *
  linarith only [e,hit]

/-- Two-knot version of the finite-action lemma. The previous left
knot need not be the left endpoint of this interval. -/
theorem finite_action (hv : ConvexOn ℝ Set.univ V) (hu : ConvexOn ℝ Set.univ U)
    {y g G p l r a B L R t : ℝ} (hg : 0 < g) (hG : g ≤ G)
    (hl : 0 < l) (ha : a ≤ l) (hlp : l ≤ p) (hp : p < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (pi : p = mix t l r) (price : B = mix t L R)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (baseline : U (y-1) ≤ V y)
    (active : V y ≤ mix p (V (y-(1-p)*g)) (U (y-1+p*g)-B)) :
    0 ≤ excess V U y ((1-a)*G) (l*G) L ∨ 0 ≤ excess V U y ((1-l)*G) (r*G) R := by
  have hpp := lt_of_lt_of_le hl hlp
  have hll := lt_of_le_of_lt hlp hp
  have hGG := lt_of_lt_of_le hg hG
  have pos := mul_pos (sub_pos.mpr hp) hg
  have k : 0 ≤ excess V U y ((1-p)*g) (p*g) B := by
    have t' := mul_le_mul_of_nonneg_left active hg.le
    unfold excess mix at *
    linarith only [t']
  have hb : 0 ≤ B := by
    rw [price]
    exact add_nonneg (mul_nonneg ht hL) (mul_nonneg (sub_nonneg.mpr ht') hR)
  have k' := widen hv hu pos (mul_pos hpp hg)
    (mul_le_mul (sub_le_sub_left hlp 1) hG hg.le (sub_nonneg.mpr hll.le))
    (mul_le_mul_of_nonneg_left hG hpp.le) (le_add_of_le_of_nonneg baseline hb) k
  rw [price,show p*G = mix t (l*G) (r*G) by rw [pi]; unfold mix; ring] at k'
  have positive := mul_pos (sub_pos.mpr hll) hGG
  rcases knot_endpoints hu positive.le ht ht' k' with left | right
  · exact Or.inl (widen hv hu positive (mul_pos hl hGG)
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1) hGG.le)
      le_rfl (le_add_of_le_of_nonneg baseline hL) left)
  · exact Or.inr right

/-- A contraction acting on any ordered real-valued functions preserves upper
comparisons between different jump sizes by this convexity computation. -/
theorem shrink (hv : ConvexOn ℝ Set.univ V) (hu : ConvexOn ℝ Set.univ U)
    {p g G y c : ℝ} (ha : 0 ≤ p) (hb : p ≤ 1) (hg : 0 ≤ g) (hG : g ≤ G)
    (base : U (y-1) ≤ V y + c)
    (large : mix p (V (y-(1-p)*G)) (U (y-1+p*G)-c) ≤ V y) :
    mix p (V (y-(1-p)*g)) (U (y-1+p*g)-c) ≤ V y := by
  rcases (hg.trans hG).eq_or_lt with eq | pos
  · have : g = G := by linarith
    exact this.symm ▸ large
  have hleft := chord hv y (-(1-p)) hg pos hG
  have hright := chord hu (y-1) p hg pos hG
  rw [show y+g*(-(1-p)) = y-(1-p)*g by ring,
    show y+G*(-(1-p)) = y-(1-p)*G by ring] at hleft
  rw [mul_comm g p, mul_comm G p] at hright
  have l := mul_le_mul_of_nonneg_left hleft ha
  have r := mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hb)
  have u := mul_le_mul_of_nonneg_left base
    (mul_nonneg (sub_nonneg.mpr hG) (sub_nonneg.mpr hb))
  have v := mul_le_mul_of_nonneg_left large hg
  apply le_of_mul_le_mul_left _ pos
  unfold mix at v ⊢
  linarith only [l,r,u,v]

/-- Larger feedback functions move the inverse point to the left.
The common selection cutoff is strictly below one. -/
theorem budget_shift {p w w' y : ℝ} {f F : ℝ → ℝ}
    (hp : p < 1) (hle : f w ≤ F w)
    (hs : StrictMono (fun t => req p t (F t)))
    (h : y = req p w (f w)) (h' : y = req p w' (F w')) :
    w' ≤ w ∧ 1+f w-w ≤ 1+F w'-w' := by
  have t : w' ≤ w := by
    apply hs.le_iff_le.mp
    dsimp only
    rw [← h',h]
    unfold req mix
    linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hp.le)]
  refine ⟨t, le_of_mul_le_mul_left ?_ (sub_pos.mpr hp)⟩
  rw [req_left] at h h'
  linarith only [t,h,h']


end
end Prophet58
