import Prophet58.Knots
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Spatial coefficient comparison and upper bounds for normalized charges. -/
namespace Prophet58
noncomputable section

def bern (t x y z : ℝ) := mix t (mix t z y) (mix t y x)

theorem bern_identity (t x y z : ℝ) :
    bern t x y z = (1-t)^2*x + 2*t*(1-t)*y + t^2*z := by
  unfold bern mix
  ring

theorem bern_mono {t x y z X Y Z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) :
    bern t x y z ≤ bern t X Y Z :=
  mix_mono ht ht' (mix_mono ht ht' hz hy) (mix_mono ht ht' hy hx)

theorem bern_jensen {F : ℝ → ℝ} (h : ConvexOn ℝ Set.univ F)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y z : ℝ) :
    F (bern t x y z) ≤ bern t (F x) (F y) (F z) :=
  (interpolate h ht ht' _ _).trans
    (mix_mono ht ht' (interpolate h ht ht' z y) (interpolate h ht ht' y x))

theorem correct {F : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ F) (hf : Monotone F)
    {q t dt e a b c x y z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : 0 ≤ dt) (hq : q ≤ bern t x y z)
    (ha : dt*F x ≤ a+e) (hb : dt*F y ≤ b+e) (hd : dt*F z ≤ c+e) :
    dt*F q ≤ bern t a b c + e := by
  have p := mul_le_mul_of_nonneg_left ((hf hq).trans (bern_jensen hc ht ht' x y z)) hp
  refine p.trans ?_
  have r := bern_mono ht ht' ha hb hd
  unfold bern mix at *
  linarith only [r]

def polar (a b c x y : ℝ) := c + b*(x+y)/2 + a*x*y

theorem restrict_piece (a b c t l r : ℝ) :
    let x := (1-t)*l+t*r
    c+b*x+a*x^2 =
      bern t (polar a b c l l) (polar a b c l r) (polar a b c r r) := by
  dsimp only
  unfold bern mix polar
  ring

theorem affine_cancel (W : ℝ → ℝ) (x z p d : ℝ) :
    mix p (W (x-z)+d) (W x+d) - (W (x-p*z)+d) =
      mix p (W (x-z)) (W x) - W (x-p*z) := by
  unfold mix
  ring

/-- An upper bound for the price from all the segments, without needing
to identify a maximizing vertex or assume a unique maximizer. -/
theorem pay_polygon {ι : Type*} (I : Finset ι) (s u w : ι → ℝ)
    (rate : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (hu : ∀ i ∈ I, w i ≤ u i) :
    rate * (∑ i ∈ I, w i) - ∑ i ∈ I, s i * w i ≤
        ∑ i ∈ I, u i * max (rate - s i) 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left (rate-s i) 0) (hw i hi)).trans
    (mul_le_mul_of_nonneg_right (hu i hi) (le_max_right _ _))

/-- The trimmed mass inequality used before integration over upper tails. -/
theorem trim {v V C c s : ℝ} (hv : v ≤ V) (hc : c ≤ C) (hs : s ≤ c)
    (h0 : s ≤ V) : max (v-C) 0 ≤ V-s := by
  exact max_le (by linarith) (sub_nonneg.mpr h0)

/-- Normalized charge on visits with probability above the mean. -/
theorem high_charge {p a g w N : ℝ} (ha : a < 1) (h : a ≤ p)
    (hg : 0 ≤ g) (hN : 0 < N) (hw : w = (1-a)*N) :
    (1-p)*g/w ≤ g/N := by
  have hpos := sub_pos.mpr ha
  rw [hw,div_le_div_iff₀ (mul_pos hpos hN) hN]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hg hN.le)]

end
end Prophet58
