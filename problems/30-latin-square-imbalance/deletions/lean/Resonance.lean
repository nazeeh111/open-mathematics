import Kernel

/-! The sharp scalar bound in the pairwise independent case. The inputs are
the probabilities of the three coordinates being the largest. Pairwise
independence places each of them in [1/4,1/2]. Both weights are allowed
to be suppressed independently. -/

namespace Balance.Resonance
noncomputable section

def curved (x : ℝ) := x * (1 - x)

def loss (x y : ℝ) := |x-y| + curved x + curved y

def keep (x : ℝ) (use : Bool) := if use then curved x else 0

def gain (p : ℝ) := 2/3 - 2*p

lemma curve_bound (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1) :
    0 ≤ curved x ∧ curved x ≤ 1/4 := by
  unfold curved
  constructor
  · exact mul_nonneg h (by linarith)
  · nlinarith [sq_nonneg (2*x-1)]

lemma loss_bound (x y : ℝ) :
    curved x + curved y ≤ loss x y ∧ loss x y ≤ 1 := by
  unfold loss curved
  constructor
  · linarith [abs_nonneg (x-y)]
  · rcases le_total y x with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [sq_nonneg (1-x), sq_nonneg y]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [sq_nonneg (1-y), sq_nonneg x]

lemma gain_range (p : ℝ) (hl : 1/4 ≤ p) (hu : p ≤ 1/2) :
    -(1/3 : ℝ) ≤ gain p ∧ gain p ≤ 1/6 := by
  unfold gain
  constructor <;> linarith

lemma sum_zero (p q r : ℝ) (ht : p + q + r = 1) :
    gain p + gain q + gain r = 0 := by
  unfold gain
  linarith

lemma one (x y : ℝ) :
    loss x y + 2 * curved x ≤ 4/3 := by
  unfold loss curved
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg (3*x-2), sq_nonneg y]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [sq_nonneg (3*x-1), sq_nonneg (1-y)]

lemma lower (x y a b u v : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ curved x) (hv : 0 ≤ v) (hv' : v ≤ curved y)
    (hu'' : u ≤ 1/4) (hv'' : v ≤ 1/4)
    (ha : -(1/3 : ℝ) ≤ a) (hb : -(1/3 : ℝ) ≤ b)
    (hc : -(1/6 : ℝ) ≤ a+b) :
    -(2/3 : ℝ) ≤ 2/3 - loss x y + 6*u*a + 6*v*b := by
  obtain ⟨_, hM⟩ := loss_bound x y
  by_cases ha' : 0 ≤ a
  · have h := one y x
    rw [show loss y x = loss x y from by unfold loss; rw [abs_sub_comm]; ring] at h
    linarith [mul_nonneg hu ha', mul_le_mul_of_nonneg_left hb hv]
  by_cases hb' : 0 ≤ b
  · linarith [one x y, mul_nonneg hv hb', mul_le_mul_of_nonneg_left ha hu]
  have x1 := mul_le_mul_of_nonpos_right hu'' (le_of_not_ge ha')
  have x2 := mul_le_mul_of_nonpos_right hv'' (le_of_not_ge hb')
  linarith

theorem envelope (x y p q r : ℝ) (useX useY : Bool)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hp : 1/4 ≤ p) (hp' : p ≤ 1/2) (hq : 1/4 ≤ q) (hq' : q ≤ 1/2)
    (hr : 1/4 ≤ r) (ht : p + q + r = 1) :
    |2/3 - loss x y + 6 * keep x useX * gain p + 6 * keep y useY * gain q| ≤ 2/3 := by
  obtain ⟨h1,h2⟩ := curve_bound x hx hx'
  obtain ⟨h3,h4⟩ := curve_bound y hy hy'
  have hu : 0 ≤ keep x useX ∧ keep x useX ≤ curved x := by
    cases useX <;> simp [keep,h1]
  have hv : 0 ≤ keep y useY ∧ keep y useY ≤ curved y := by
    cases useY <;> simp [keep,h3]
  obtain ⟨h5,h6⟩ := gain_range p hp hp'
  obtain ⟨h7,h8⟩ := gain_range q hq hq'
  have h9 : gain r ≤ 1/6 := by unfold gain; linarith
  rw [abs_le]
  constructor
  · exact lower _ _ _ _ _ _ hu.1 hu.2 hv.1 hv.2 (hu.2.trans h2) (hv.2.trans h4)
      h5 h7 (by linarith [sum_zero p q r ht])
  · linarith [hu.2, hv.2, (loss_bound x y).1,
      mul_le_mul_of_nonneg_left h6 hu.1, mul_le_mul_of_nonneg_left h8 hv.1]

theorem no_correction (m : ℝ) (h : 0 ≤ m) (h' : m ≤ 4/3) :
    |2/3 - m| ≤ 2/3 := by
  rw [abs_le]
  constructor <;> linarith

end
end Balance.Resonance
