import Comparison.Frame

/-! The one-sided test extends from a single reference budget to
arbitrarily many passes. The limiting check only requires a line on
the right of the parent level. -/
namespace Prophet58.Encounter.Wait
open Set
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 5600

variable {L j k m : ℕ} {K P M B s μ C t y u v a b : ℝ} {W H : ℝ → ℝ}

structure Pair (L j : ℕ) (K P s μ t y : ℝ) (W H : ℝ → ℝ) : Prop where
  slopes : ∃ u v d, Contact L j t (1/P) K P s μ u v y W H ∧
    direction L t 0 s u d ∧ (∀ z ∈ Icc y 1, W z-W y ≤ d*(z-y))

theorem Pair.later (f : Pair L j K P s μ t y W H) (pos : 0 < P) (l : P ≤ M) :
    ∃ u v, Contact L j t (1/M) K M s μ u v y W H := by
  obtain ⟨u,v,d,x,g,r⟩ := f.slopes
  have mp := pos.trans_le l
  let p := P/M
  have pl : 0 ≤ p := div_nonneg pos.le mp.le
  have pu : p ≤ 1 := (div_le_one mp).mpr l
  have fm : M*p=P := mul_div_cancel₀ _ mp.ne'
  have q : p*(1/P)=1/M := by
    dsimp only [p]
    field_simp
    ring
  refine ⟨u,mix p v d,?_,?_⟩
  · intro X Xp
    have w := mix_mono pl pu (x.guard X Xp) (g X Xp)
    rw [← q]
    unfold mix at w ⊢
    linarith only [w]
  intro i hi z hz l hl
  have w := x.price i hi z hz l hl
  have m₀ := mul_le_mul_of_nonneg_left (r z hz)
    (mul_nonneg mp.le (sub_nonneg.mpr pu))
  rw [← fm] at w
  unfold mix
  linarith only [w,m₀]

structure Station (L j : ℕ) (K P s μ B t : ℝ) (W H : ℝ → ℝ) : Prop where
  base : 0 ≤ W 0
  bound : ∀ x ∈ Icc (0:ℝ) 1, W x ≤ s*B
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ H x
  shape : ∀ p ∈ Ioo (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
    mix p (W x) (W z) ≤ W (mix p x z)
  fit : ∀ y ∈ Icc (0:ℝ) 1, Pair L j K P s μ t y W H

theorem Station.all (f : Station L j (k+1) P s μ B t W H)
    (sp : 0 < s) (lp : 0 < L) (low : (L:ℝ) ≤ P) (size : P ≤ (m:ℝ)+2) :
    Frame m (Support.price k m j s μ) B t (fun x => W x/s) (fun x => H x/s) := by
  have e : L ≤ m+2 := by exact_mod_cast low.trans size
  have pp := lt_of_lt_of_le (Nat.cast_pos.mpr lp : (0:ℝ) < L) low
  exact Frame.from_price sp lp e f.base f.bound f.pos f.shape
    (fun y hy => (f.fit y hy).later pp size)

theorem direction.linear {u₀ u₁ v₀ v₁ δ : ℝ}
    (e : direction L t δ s u₀ v₀) (f : direction L t δ s u₁ v₁)
    (pl : 0 ≤ a) (pu : a ≤ 1) :
    direction L t δ s (mix a u₀ u₁) (mix a v₀ v₁) := by
  intro X h
  have z := mix_mono pl pu (e X h) (f X h)
  unfold mix at z ⊢
  linarith only [z]

/-- Two integer-power tests give a sufficient condition for a
support line to the kernel. The tangent can touch outside the unit
interval, and the old edge constraint has disappeared. -/
theorem straight {δ d : ℝ} (n : ℕ) (sd : 0 ≤ d) (gs : 0 ≤ s)
    (slope : 0 ≤ t*s-δ*u)
    (left : s*(1-((n:ℝ)+1)*d^n+(n:ℝ)*d^(n+1)) ≤ u-v)
    (right : s*(1+(n:ℝ)*d^(n+1)) ≤ u-v+((n:ℝ)+1)*(t*s-δ*u)) :
    direction (n+1) t δ s u v := by
  intro x hx
  let l := (n:ℝ)+1
  have pl : 0 < l := by dsimp [l]; positivity
  rcases le_total x l with a|a
  · have y : 0 ≤ 1-x/l := sub_nonneg.mpr ((div_le_one pl).mpr a)
    have f := tangent n y sd
    change l*(1-x/l)*d^n ≤ _ at f
    rw [mul_sub,mul_one,mul_div_cancel₀ _ pl.ne'] at f
    have ex : kernel (n+1) x = (1-x/l)^(n+1) := by
      rw [kernel,Nat.cast_succ,max_eq_right y]
    rw [ex]
    apply le_of_mul_le_mul_left _ pl
    have q := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr a)
    have r := mul_le_mul_of_nonneg_left right hx
    dsimp only [l] at q ⊢
    linarith only [mul_le_mul_of_nonneg_left f (mul_nonneg pl.le gs),q,r]
  have g := mul_nonneg gs (pow_nonneg (le_max_left 0 (1-x/((n+1:ℕ):ℝ))) (n+1))
  have w := mul_nonneg (sub_nonneg.mpr a) slope
  have y := mul_nonneg gs (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (pow_nonneg sd (n+1)))
  dsimp only [l] at w
  unfold kernel
  linarith only [right,g,w,y]

#print axioms Station.all
end
end Prophet58.Encounter.Wait
