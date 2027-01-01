import Comparison.Integral

/-! Exactness of the quadratic test. This lets us replace cell tests
by a proof about any larger region containing the cell. -/
namespace Prophet58.Encounter.Wait
open Set
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 6200

variable {a b c d e f x y z : ℝ}

theorem Side.of_nonneg
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ a*x*x+b*y*y+2*d*x*y) :
    Side a b d := by
  have p : 0 ≤ a := by simpa using h 1 0 zero_le_one le_rfl
  have q : 0 ≤ b := by simpa using h 0 1 le_rfl zero_le_one
  refine ⟨p,q,?_⟩
  rcases le_or_gt 0 d with r|r
  · exact Or.inl r
  right
  have n := neg_nonneg.mpr r.le
  rcases p.eq_or_lt with k|k
  · have v := h (b+1) (-d) (by positivity) n
    rw [← k] at v ⊢
    linarith only [v, mul_nonneg q (sq_nonneg d)]
  apply le_of_mul_le_mul_left _ k
  linarith only [h (-d) a n p]

def positiveForm (a b c d e f : ℝ) :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ form a b c d e f x y z

theorem positiveForm.side (h : positiveForm a b c d e f) : Side a b d := by
  apply Side.of_nonneg
  intro x y u v
  have p := h x y 0 u v le_rfl
  unfold form at p
  linarith only [p]

theorem positiveForm.pivot (h : positiveForm a b c d e f) (u : d < 0) (v : e < 0) :
    hinge a b c d e f := by
  have w := h.side
  have ap : 0 < a := by
    rcases w.2.2 with s|s
    · exact (not_le.mpr u s).elim
    have p := (mul_pos_of_neg_of_neg u u).trans_le s
    exact pos_of_mul_pos_left p w.2.1
  refine ⟨ap,Side.of_nonneg ?_⟩
  intro y z yl zl
  have t := h (-(d*y+e*z)) (a*y) (a*z)
    (neg_nonneg.mpr (add_nonpos (mul_nonpos_of_nonpos_of_nonneg u.le yl)
      (mul_nonpos_of_nonpos_of_nonneg v.le zl))) (mul_nonneg ap.le yl) (mul_nonneg ap.le zl)
  unfold form at t
  apply nonneg_of_mul_nonneg_right _ ap
  linarith only [t]

theorem Triangle.of_nonneg (h : positiveForm a b c d e f) :
    Triangle a b c d e f := by
  have p : positiveForm a c b e d f := by
    intro x y z xl yl zl
    rw [show form a c b e d f x y z = form a b c d e f x z y by unfold form;ring]
    exact h x z y xl zl yl
  have q : positiveForm b c a f d e := by
    intro x y z xl yl zl
    rw [show form b c a f d e x y z = form a b c d e f z x y by unfold form;ring]
    exact h z x y zl xl yl
  refine ⟨h.side,p.side,q.side,?_⟩
  by_cases de : 0 ≤ d ∧ 0 ≤ e
  · exact Or.inl de
  right
  by_cases df : 0 ≤ d ∧ 0 ≤ f
  · exact Or.inl df
  right
  by_cases ef : 0 ≤ e ∧ 0 ≤ f
  · exact Or.inl ef
  right
  rcases lt_or_ge 0 d with dl|dl
  · have el : e < 0 := not_le.mp fun l => de ⟨dl.le,l⟩
    have fl : f < 0 := not_le.mp fun l => df ⟨dl.le,l⟩
    right;right
    apply positiveForm.pivot _ el fl
    intro x y z xl yl zl
    rw [show form c a b e f d x y z = form a b c d e f y z x by unfold form;ring]
    exact h y z x yl zl xl
  rcases le_or_gt 0 e with el|el
  · have fl : f < 0 := not_le.mp fun l => ef ⟨el,l⟩
    have d₀ : d < 0 := not_le.mp fun l => de ⟨l,el⟩
    right;left
    apply positiveForm.pivot _ d₀ fl
    intro x y z xl yl zl
    rw [show form b a c d f e x y z = form a b c d e f y x z by unfold form;ring]
    exact h y x z yl xl zl
  rcases dl.eq_or_lt with dl|dl
  · have fl : f < 0 := not_le.mp fun l => df ⟨dl.ge,l⟩
    right;right
    apply positiveForm.pivot _ el fl
    intro x y z xl yl zl
    rw [show form c a b e f d x y z = form a b c d e f y z x by unfold form;ring]
    exact h y z x yl zl xl
  exact Or.inl (h.pivot dl el)

theorem unit_form
    (h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=1 →
      0 ≤ form a b c d e f x y z) : positiveForm a b c d e f := by
  intro x y z xl yl zl
  let s := x+y+z
  have p : 0 ≤ s := by dsimp [s];positivity
  rcases p.eq_or_lt with g|g
  · dsimp only [s] at g
    rw [show x=0 by linarith,show y=0 by linarith,show z=0 by linarith]
    simp [form]
  have t := h (x/s) (y/s) (z/s) (div_nonneg xl p) (div_nonneg yl p) (div_nonneg zl p)
    (by rw [← add_div,← add_div]; exact div_self g.ne')
  have l := mul_nonneg (sq_nonneg s) t
  rwa [show s^2 * form a b c d e f (x/s) (y/s) (z/s) = form a b c d e f x y z by
    unfold form;field_simp;ring] at l

theorem Square.exact :
    Square a b c d e f ↔ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      0 ≤ patch a b c d e f x y := by
  constructor
  · exact fun q _ u _ v => q.nonneg u.1 u.2 v.1 v.2
  intro h
  constructor
  · apply Triangle.of_nonneg
    apply unit_form
    intro x y z xl yl zl s
    have p := h y ⟨yl,by linarith⟩ z ⟨zl,by linarith⟩
    rw [show x = 1-y-z by linarith]
    unfold form
    unfold patch at p
    linarith only [p]
  apply Triangle.of_nonneg
  apply unit_form
  intro x y z xl yl zl s
  have p := h (1-y) ⟨by linarith,by linarith⟩ (1-z) ⟨by linarith,by linarith⟩
  rw [show x = 1-y-z by linarith]
  unfold form
  unfold patch at p
  linarith only [p]

#print axioms Square.exact
end
end Prophet58.Encounter.Wait
