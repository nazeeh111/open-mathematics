import Arithmetic
import Balance

/-! Consequence of the two scaled estimates in the order-88 argument. -/
namespace Balance.Order88

private theorem first (b : ℤ) (h : 0 ≤ b) (l : b ≤ 16) :
    87*85*4047 < lower b := by
  have e := at_rank b h (by omega)
  simp only [test, if_pos l, Bool.and_eq_true] at e
  exact of_decide_eq_true e.2

private theorem middle (b : ℤ) (h : 16 < b) (l : b ≤ 18) :
    87*(60*4047+25*1200) ≤ lower b := by
  have e := at_rank b (by omega) (by omega)
  simp only [test, if_neg (not_le.mpr h), if_pos l, Bool.and_eq_true] at e
  exact of_decide_eq_true e.2.1.1.1

private theorem last (b : ℤ) (h : 16 < b) (l : b ≤ 43) :
    0 < gap b (start b) ∧ W b < 2*(85-b)*gap b (start b) ∧
    W b * (V b + 6*87*88*start b) < 6*88*gap b (start b)^2 := by
  have e := at_rank b (by omega) l
  simp only [test, if_neg (not_le.mpr h), Bool.and_eq_true] at e
  exact ⟨of_decide_eq_true e.2.1.1.2, of_decide_eq_true e.2.1.2, of_decide_eq_true e.2.2⟩

private lemma grow (b y : ℤ) (h : 16 < b) (l : b ≤ 43) (hy : start b ≤ y) :
    0 < gap b y ∧ W b * (V b + 6*87*88*y) < 6*88*gap b y^2 := by
  obtain ⟨hp,hd,hq⟩ := last b h l
  have hb : 0 ≤ 85-b := by omega
  have hm : gap b (start b) ≤ gap b y := by
    unfold gap
    linarith [mul_le_mul_of_nonneg_left hy hb]
  have hp' : 0 < (85-b)*(gap b y+gap b (start b))-W b := by
    linarith [mul_le_mul_of_nonneg_left hm hb]
  have pos := mul_nonneg (sub_nonneg.mpr hy) hp'.le
  have key : 6*88*gap b y^2 - W b*(V b+6*87*88*y) =
      6*88*gap b (start b)^2 - W b*(V b+6*87*88*start b) +
      6*88*87*((y-start b)*((85-b)*(gap b y+gap b (start b))-W b)) := by
    unfold gap
    ring
  exact ⟨by omega, by linarith⟩

/-- The arguments establishing the bounds low and high from a group
table are given in the paper. These are implications under the putative
small excess, since that bound is also used in the spectral estimate. -/
theorem penalty (b X Y : ℤ) (h : 0 ≤ b) (l : b ≤ 43) (hn : 0 ≤ Y)
    (low : X+Y ≤ 4047 → b ≤ 18 → lower b ≤ 87*(85*Y+60*X))
    (high : X+Y ≤ 4047 → 17 ≤ b → 0 < E b - 87*(85*X + b*Y) →
      6*88*(E b - 87*(85*X + b*Y))^2 ≤ W b * (V b + 6*87*88*Y))
    (hx : 0 ≤ X) : 4048 ≤ X+Y := by
  by_contra bad
  have cap : X+Y ≤ 4047 := by omega
  have hb : 16 < b := by
    by_contra v
    have v : b ≤ 16 := by omega
    have := first b h v
    have := low cap (by omega)
    omega
  have hy : start b ≤ Y := by
    unfold start
    split
    next h' =>
      have := middle b hb h'
      have := low cap h'
      omega
    next => exact hn
  obtain ⟨pos,strict⟩ := grow b Y hb l hy
  have cmp : gap b Y ≤ E b - 87*(85*X + b*Y) := by
    unfold gap
    linarith
  have squ := mul_self_le_mul_self pos.le cmp
  have bound := high cap hb (lt_of_lt_of_le pos cmp)
  simp only [pow_two] at strict bound
  linarith

theorem final_value (X Y t : ℤ) (hp : 4048 ≤ X+Y)
    (hs : 3*t = 4*88*87 + 12*(X+Y)) : 3*8800 ≤ t := by omega

#print axioms penalty
#print axioms final_value
end Balance.Order88
