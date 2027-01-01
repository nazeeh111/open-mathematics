import Comparison.OneSide

/-! A point of the time partition. Its tests do not involve an
interval length. All the tests are affine in the pair of functions and
in time. This includes the signed one-sided comparison. -/
namespace Prophet58.Encounter.Wait
open Set Channel
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 6500

def fixed (m : ℕ) : Clock := ⟨m+2,by positivity,fun _ => 0,fun _ => le_rfl⟩

structure Frame (m : ℕ) (fee : ℝ → ℝ) (B t : ℝ) (W H : ℝ → ℝ) : Prop where
  base : 0 ≤ W 0
  bound : ∀ x ∈ Icc (0:ℝ) 1, W x ≤ B
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ H x
  shape : ∀ p ∈ Ioo (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
    mix p (W x) (W z) ≤ W (mix p x z)
  test : ∀ p ∈ Ioo (0:ℝ) 1, ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y < z → z ≤ 1 →
    y < mix p x z → ∀ d ∈ Icc (0:ℝ) 1, p*(y-x) = d*((1-p)*(z-y)) →
      row (fixed m) m p x y z d (fee p) t W H

variable {k m j L : ℕ} {fee : ℝ → ℝ} {a b B t r s μ p : ℝ}
  {W H U J : ℝ → ℝ}

def blend (p : ℝ) (W U : ℝ → ℝ) : ℝ → ℝ := fun y => mix p (W y) (U y)

theorem Frame.mix_time (x : Frame m fee B t W H) (y : Frame m fee B r U J)
    (pl : 0 ≤ p) (pr : p ≤ 1) :
    Frame m fee B (mix p t r) (blend p W U) (blend p H J) := by
  have q := sub_nonneg.mpr pr
  refine ⟨add_nonneg (mul_nonneg pl x.base) (mul_nonneg q y.base),?_,?_,?_,?_⟩
  · intro i hi
    have v := mix_mono pl pr (x.bound i hi) (y.bound i hi)
    exact v.trans_eq (by unfold mix;ring)
  · intro i hi
    exact add_nonneg (mul_nonneg pl (x.pos i hi)) (mul_nonneg q (y.pos i hi))
  · intro d hd i hi z hz
    have v := mix_mono pl pr (x.shape d hd i hi z hz) (y.shape d hd i hi z hz)
    unfold blend mix
    unfold mix at v
    linarith only [v]
  intro e he l h z a d c u g f fr ef
  have v := mix_mono pl pr (x.test e he l h z a d c u g f fr ef)
    (y.test e he l h z a d c u g f fr ef)
  unfold row blend mix
  unfold mix at v
  linarith only [v]

theorem Frame.raise (x : Frame m fee B t W H) (ha : 0 ≤ a) (hb : B+a ≤ b) :
    Frame m fee b t (fun y => W y+a) H := by
  refine ⟨add_nonneg x.base ha,fun i hi => (add_le_add (x.bound i hi) (le_refl a)).trans hb,
    x.pos,?_,?_⟩
  · intro p hp i hi z hz
    have u := x.shape p hp i hi z hz
    unfold mix at u ⊢
    linarith only [u]
  intro p hp i y z il ir zl zr l d hd e
  have u := x.test p hp i y z il ir zl zr l d hd e
  unfold row at u ⊢
  dsimp only
  linarith only [u]

theorem Frame.from_price (sp : 0 < s) (lp : 0 < L) (lo : L ≤ m+2)
    (base : 0 ≤ W 0)
    (high : ∀ x ∈ Icc (0:ℝ) 1, W x ≤ s*B)
    (pos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ H x)
    (shape : ∀ p ∈ Ioo (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
      mix p (W x) (W z) ≤ W (mix p x z))
    (fit : ∀ y ∈ Icc (0:ℝ) 1, ∃ u v, Contact L j t (1/((m:ℝ)+2))
       (k+1) (m+2) s μ u v y W H) :
    Frame m (Support.price k m j s μ) B t (fun x => W x/s) (fun x => H x/s) := by
  refine ⟨div_nonneg base sp.le,?_,fun i hi => div_nonneg (pos i hi) sp.le,?_,?_⟩
  · intro i hi
    rw [div_le_iff₀ sp,mul_comm]
    exact high i hi
  · intro p hp x hx z hz
    unfold mix
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (shape p hp x hx z hz) sp.le
  intro p hp x y z xl xy yz zr _ d hd eq
  obtain ⟨u,v,a⟩ := fit y ⟨xl.trans xy,yz.le.trans zr⟩
  exact Contact.requirement (c:=fixed m) a lp lo sp rfl (mul_div_cancel₀ _ (by
    change (m:ℝ)+2 ≠ 0
    positivity)) hp ⟨xl,xy⟩ ⟨yz.le,zr⟩ hd eq

theorem Frame.stop (m : ℕ) (low : 0 ≤ B)
    (free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p) :
    Frame m fee B 1 (fun _ => B) (fun _ => 0) := by
  refine ⟨low,fun _ _ => le_rfl, fun _ _ => le_rfl,?_,?_⟩
  · intro p hp x hx z hz
    exact le_of_eq (by unfold mix;ring)
  intro p hp x y z l h g u _ d hd eq
  have a := mul_nonneg hp.1.le (sub_nonneg.mpr h)
  have b := mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr g.le)
  have m₀ := max_profit m (d:=1) a b ⟨zero_le_one,le_rfl⟩
  have s : splitAt (p*(y-x)) ((1-p)*(z-y)) = d := by
    have pos := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr g)
    rw [splitAt,eq]
    split
    · exact mul_div_cancel_right₀ _ pos.ne'
    next f =>
      have o := not_lt.mp f
      exact le_antisymm (le_of_mul_le_mul_right (by rw [one_mul];exact o) pos) hd.2
  rw [s] at m₀
  unfold profit at m₀
  simp only [takeMass,passMass,one_pow,mul_one] at m₀
  unfold row offset mix fixed
  simp only [takeMass,passMass,mul_one,mul_zero,add_zero]
  linarith only [m₀,free p hp]

#print axioms Frame.stop
#print axioms Frame.from_price
end
end Prophet58.Encounter.Wait
