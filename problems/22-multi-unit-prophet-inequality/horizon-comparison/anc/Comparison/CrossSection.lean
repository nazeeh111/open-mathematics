import Comparison.Supports

/-! A pair of moving lines and the limiting supporting line imply
both price tests on a whole interval of parent levels. Nonnegativity
of the expenditure and concavity of the profile follow as well. -/
namespace Prophet58.Encounter.Wait
noncomputable section
open Set
set_option maxHeartbeats 6200000
set_option maxRecDepth 7200

def lineOn (c : Piece) (lo hi scale : ℝ) (A : Controls) : Ray :=
  ⟨scale*lo,scale*hi,
    ⟨scale*(c.data.left-lo*c.lo)+A.left,
     scale*(c.data.mid-(lo*c.hi+hi*c.lo)/2)+A.mid,
     scale*(c.data.right-hi*c.hi)+A.right⟩⟩

def nilCost : Controls := ⟨0,0,0⟩

def Controls.neg (R : Controls) : Controls := ⟨-R.left,-R.mid,-R.right⟩

theorem lineOn.value (c : Piece) (lo hi b : ℝ) (A : Controls) (p x : ℝ) :
    (lineOn c lo hi b A).atPoint p x = b*(c.data.atPoint p +
       lerp lo hi p * (x-lerp c.lo c.hi p)) + A.atPoint p := by
  simp only [lineOn,Ray.atPoint,Controls.atPoint,lerp]
  ring

def Fund (j : ℕ) (K μ A R : ℝ) :=
  ∀ l : ℝ, 0 ≤ l → l*K*A ≤ R+μ*l^(j+1)

variable {L j : ℕ} {K μ A R t p B s P y l r : ℝ}

theorem Fund.at_tangent (z : ℝ) (zp : 0 ≤ z) (mp : 0 ≤ μ)
    (w : K*A ≤ μ*((j:ℝ)+1)*z^j)
    (q : μ*j*z^(j+1) ≤ R) : Fund j K μ A R := by
  intro x h
  linarith only [mul_le_mul_of_nonneg_left w h,q,
    mul_le_mul_of_nonneg_left (tangent j h zp) mp]

def Paid (j : ℕ) (K μ : ℝ) (A R : Controls) :=
  Fund j K μ A.left R.left ∧ Fund j K μ A.mid R.mid ∧ Fund j K μ A.right R.right

theorem Paid.price {A R : Controls} (u : Paid j K μ A R) (h : p ∈ Icc (0:ℝ) 1) :
    Fund j K μ (A.atPoint p) (R.atPoint p) := by
  intro x hx
  have v := mul_le_mul_of_nonneg_left (u.1 x hx) (sq_nonneg (1-p))
  have w := mul_le_mul_of_nonneg_left (u.2.1 x hx)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.1) (sub_nonneg.mpr h.2))
  have z := mul_le_mul_of_nonneg_left (u.2.2 x hx) (sq_nonneg p)
  unfold Controls.atPoint
  linarith only [v,w,z]

structure Slopes where
  u : ℝ
  v : ℝ
  d : ℝ

def Slopes.check (a : Slopes) (L : ℕ) (t P s : ℝ) :=
  direction L t (1/P) s a.u a.v ∧ direction L t 0 s a.u a.d

theorem slopeLine {δ u v w z : ℝ}
    (f : direction L t δ s u v) (g : direction L t δ s w z)
    (a : p ∈ Icc (0:ℝ) 1) :
    direction L t δ s (lerp u w p) (lerp v z p) := by
  rw [show lerp u w p = mix p w u by unfold mix lerp;ring,
    show lerp v z p = mix p z v by unfold mix lerp;ring]
  exact g.linear f a.1 a.2

def both (L j : ℕ) (K P s μ t y : ℝ) (W H : ℝ → ℝ) :=
  ∃ u v d, Contact L j t (1/P) K P s μ u v y W H ∧
    direction L t 0 s u d ∧ (∀ z ∈ Icc (0:ℝ) 1, W z-W y ≤ d*(z-y))

structure Cross (L j : ℕ) (K P s μ t : ℝ) (W H : ℝ → ℝ) (c : Piece)
    (a b : Slopes) (U V : Controls) : Prop where
  left : a.check L t P s
  right : b.check L t P s
  lower : ∀ p ∈ Icc (0:ℝ) 1, c.data.atPoint p ≤ W (lerp c.lo c.hi p)
  take : (lineOn c a.u b.u 1 U).support W
  pass : (lineOn c a.v b.v P V.neg).support (fun z => P*W z-H z)
  top : (lineOn c a.d b.d 1 nilCost).support W
  paid : Paid j K μ U V

variable {c : Piece} {a b : Slopes} {U V : Controls} {W H : ℝ → ℝ}

theorem Cross.sound (g : Cross L j K P s μ t W H c a b U V)
    (kp : 0 ≤ K) (pp : 0 ≤ P) (h : p ∈ Icc (0:ℝ) 1)
    (eq : y=lerp c.lo c.hi p) (hy : y ∈ Icc (0:ℝ) 1) :
    both L j K P s μ t y W H := by
  subst y
  have w := g.lower p h
  refine ⟨lerp a.u b.u p,lerp a.v b.v p,lerp a.d b.d p,
    ⟨slopeLine g.left.1 g.right.1 h,?_⟩,slopeLine g.left.2 g.right.2 h,?_⟩
  · intro x hx z hz l hl
    have fx := g.take p h x ⟨hx.1,hx.2.trans hy.2⟩
    have fz := g.pass p h z ⟨hy.1.trans hz.1,hz.2⟩
    rw [lineOn.value] at fx fz
    have n : V.neg.atPoint p = -V.atPoint p := by
      simp only [Controls.neg,Controls.atPoint]
      ring
    rw [n] at fz
    dsimp only at fz
    linarith only [mul_le_mul_of_nonneg_left fx (mul_nonneg hl kp),fz,
      mul_le_mul_of_nonneg_left w (mul_nonneg hl kp),
      mul_le_mul_of_nonneg_left w pp,g.paid.price h l hl]
  intro z hz
  have e := g.top p h z hz
  rw [lineOn.value,show nilCost.atPoint p=0 by simp [nilCost,Controls.atPoint]] at e
  linarith only [e,w]

theorem Station.of_both (base : 0 ≤ W 0)
    (bound : ∀ x ∈ Icc (0:ℝ) 1, W x ≤ s*B)
    (f : ∀ y ∈ Icc (0:ℝ) 1, both L j K P s μ t y W H) :
    Station L j K P s μ B t W H := by
  refine ⟨base,bound,?_,?_,?_⟩
  · intro y hy
    obtain ⟨_,_,_,u,_⟩ := f y hy
    have p := u.price y ⟨hy.1,le_rfl⟩ y ⟨le_rfl,hy.2⟩ 0 le_rfl
    simpa [zero_pow (by omega : j+1 ≠ 0)] using p
  · intro p hp x hx z hz
    have y : mix p x z ∈ Icc (0:ℝ) 1 := by
      have l := mix_mono hp.1.le hp.2.le hx.1 hz.1
      have h := mix_mono hp.1.le hp.2.le hx.2 hz.2
      exact ⟨by simpa [mix] using l,h.trans_eq (by unfold mix;ring)⟩
    obtain ⟨_,_,_,_,_,v⟩ := f _ y
    have e := mix_mono hp.1.le hp.2.le (v x hx) (v z hz)
    unfold mix at e ⊢
    linarith only [e]
  intro y hy
  obtain ⟨u,v,d,a,b,c⟩ := f y hy
  exact ⟨u,v,d,a,b,fun z hz => c z ⟨hy.1.trans hz.1,hz.2⟩⟩

#print axioms Station.of_both
#print axioms Cross.sound
end
end Prophet58.Encounter.Wait
