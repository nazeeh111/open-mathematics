import Prophet58.Tree
import Mathlib.Tactic.FieldSimp

/-! Rounding of the rectangular recursion. Values in these lemmas
are arbitrary real scalars. They require no shape hypothesis on
the computed table. -/

namespace Prophet58
noncomputable section

/-- Round the probability on the smaller value down and both values up. -/
theorem round_mix {p q a b x y : ℝ} (ha : a ≤ b) (hx : a ≤ x) (hy : b ≤ y)
    (hq : 0 ≤ q) (hp : p ≤ 1) (hle : q ≤ p) :
    mix p a b ≤ mix q x y := by
  have h := mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr ha)
  apply le_trans _ (mix_mono hq (hle.trans hp) hx hy)
  unfold mix
  linarith only [h]

theorem self_left {x u p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : u ≤ x) :
    mix p x u ≤ x := by
  apply (mix_mono hp hp' le_rfl hu).trans
  exact le_of_eq (by unfold mix; ring)

/-- Rejection before payment lies above the waiting value whenever
the tested inequality holds and the selection term is no larger. -/
theorem rejection_high {x u v fee p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hu : u ≤ x) (hf : 0 ≤ fee) (h : x ≤ mix p u (v-fee)) :
    x ≤ v := by
  have e := mul_le_mul_of_nonneg_left hu hp
  have a := mul_nonneg (sub_nonneg.mpr hp'.le) hf
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp')
  unfold mix at h
  linarith only [e,a,h]

/-- Eliminate the true self-loop, round its remaining weight down,
and deduct a lower bound on the normalized fee. -/
theorem rounded_step {x u v u' v' p q t c d : ℝ}
    (hp : 0 ≤ p) (hp' : p < 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : u ≤ x) (hup : u ≤ u') (hvp : v ≤ v') (hc : 0 ≤ c)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : q * (1-p*t) ≤ p * (1-t))
    (hf : (1-p*t)*d ≤ (1-p)*c)
    (h : x ≤ mix p (mix t x u) (v-c)) :
    x ≤ mix q u' v' - d := by
  have hv := rejection_high hp hp' (self_left ht ht' hu) hc h
  have rel := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (hu.trans hv))
  have pos : 0 < 1-p*t := by
    have e := mul_le_mul_of_nonneg_left ht' hp
    linarith only [e,hp']
  refine le_trans ?_ (sub_le_sub (mix_mono hq hq' hup hvp) (le_refl d))
  apply le_of_mul_le_mul_left _ pos
  unfold mix at h ⊢
  linarith only [rel,h,hf]

/-- At the artificial left boundary the selection value can be
replaced by x itself. -/
theorem left_edge {x z p c : ℝ} (hp : p < 1)
    (h : x ≤ mix p x (z-c)) : x ≤ z-c := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  unfold mix at h
  linarith only [h]

theorem self_removal {p t : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t ≤ 1) (x u v : ℝ) :
    x ≤ mix p (mix t x u) v ↔
      x ≤ (p*(1-t)*u+(1-p)*v)/(1-p*t) := by
  have pos : 0 < 1-p*t := by
    have e := mul_le_mul_of_nonneg_left ht hp
    linarith only [hp',e]
  rw [le_div_iff₀ pos]
  unfold mix
  constructor <;> intro h <;> linarith only [h]

/-- A sufficient exact test for an upper jump. -/
theorem jump_bound {g : ℝ → ℝ} {p G w y₀ : ℝ}
    (hp : p < 1) (h : StrictMono (fun x => x+(1-p)*g x))
    (base : y₀ ≤ w+(1-p)*g w) (hg : Antitone g)
    (test : g (y₀-(1-p)*G) ≤ G) :
    g w ≤ G := by
  have t := mul_le_mul_of_nonneg_left test (sub_nonneg.mpr hp.le)
  have le : y₀-(1-p)*G ≤ w := by
    apply h.le_iff_le.mp
    dsimp only
    linarith only [t,base]
  exact (hg le).trans test

theorem slope_average {p q a b c d : ℝ} (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hab : a ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    mix p a b ≤ mix q c d :=
  round_mix hab hac hbd hq hp' hqp

end
end Prophet58
