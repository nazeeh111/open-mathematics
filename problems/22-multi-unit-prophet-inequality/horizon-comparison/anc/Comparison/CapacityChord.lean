import Comparison.Scale

/-! At fixed pass budget the stopped loss is concave when written as
a function of the scale D. Capacity itself is convex in D. -/
namespace Prophet58.Capacity
open Affine
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 5200

def atWeight (p x y : ℝ) := (1-p)*x+p*y

variable {p x y z X Y P K A B : ℝ}

theorem weighted (a : 0 ≤ p) (b : p ≤ 1) (u : x ≤ X) (v : y ≤ Y) :
    atWeight p x y ≤ atWeight p X Y :=
  add_le_add (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr b))
    (mul_le_mul_of_nonneg_left v a)

theorem weighted_pos (a : 0 ≤ p) (b : p ≤ 1) (u : 0 ≤ x) (v : 0 ≤ y) :
    0 ≤ atWeight p x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr b) u) (mul_nonneg a v)

theorem ordered_product (a : 0 ≤ p) (b : p ≤ 1) (u : x ≤ y) (v : X ≤ Y) :
    atWeight p x y * atWeight p X Y ≤ atWeight p (x*X) (y*Y) := by
  have h := mul_nonneg (mul_nonneg a (sub_nonneg.mpr b))
    (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v))
  unfold atWeight
  linarith only [h]

theorem squared (a : 0 ≤ p) (b : p ≤ 1) (u : x ≤ y) :
    atWeight p x y ^ 2 ≤ atWeight p (x^2) (y^2) := by
  simpa only [sq] using ordered_product a b u u

theorem cubed (a : 0 ≤ p) (b : p ≤ 1) (l : 0 ≤ x) (u : x ≤ y) :
    atWeight p x y ^ 3 ≤ atWeight p (x^3) (y^3) := by
  have w := weighted_pos a b l (l.trans u)
  rw [pow_succ,pow_succ x 2,pow_succ y 2]
  exact (mul_le_mul_of_nonneg_right (squared a b u) w).trans
    (ordered_product a b (pow_le_pow_left₀ l u 2) u)

theorem inverse (a : 0 ≤ p) (b : p ≤ 1) (l : 0 < x) (u : x ≤ y) :
    1/atWeight p x y ≤ atWeight p (1/x) (1/y) := by
  have yp := l.trans_le u
  have lo : x ≤ atWeight p x y := by
    unfold atWeight
    linarith only [mul_le_mul_of_nonneg_left u a]
  rw [div_le_iff₀ (l.trans_le lo)]
  have r : 1/y ≤ 1/x := one_div_le_one_div_of_le l u
  have h := mul_nonneg (mul_nonneg a (sub_nonneg.mpr b))
    (mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr u))
  have j : 1/x*x=1 := one_div_mul_cancel l.ne'
  have k : 1/y*y=1 := one_div_mul_cancel yp.ne'
  calc
    _ = atWeight p (1/x*x) (1/y*y) := by rw [j,k];unfold atWeight;ring
    _ ≤ _ := by unfold atWeight;linarith only [h]

def loss (P x : ℝ) :=
  1175/10000 + (15265/100000-7/100/P)*x -
    (1175/10000/P)*x^2 - 15/1000*(1/x) - (18/1000/P^2)*x^3

theorem loss_eq (k : 0 < K) (m : 0 < P) :
    Moment.estimate K P = loss P (size K P) := by
  have d := size_pos k m
  have e : size K P/K = 1/size K P - size K P/P := by
    field_simp
    linarith only [size_sq k m]
  change size K P * Moment.target (size K P/P) (size K P/K) = _
  rw [e]
  unfold Moment.target loss
  field_simp
  ring

theorem concave_loss (m : 0 < P) (a : 0 ≤ p) (b : p ≤ 1) (l : 0 < x) (u : x ≤ y) :
    atWeight p (loss P x) (loss P y) ≤ loss P (atWeight p x y) := by
  have q := mul_le_mul_of_nonneg_left (squared a b u)
    (show 0 ≤ (1175:ℝ)/10000/P by positivity)
  have r := mul_le_mul_of_nonneg_left (cubed a b l.le u)
    (show 0 ≤ (18:ℝ)/1000/P^2 by positivity)
  have h := inverse a b l u
  unfold loss atWeight
  unfold atWeight at q r h
  linarith only [q,r,h]

theorem scale_relation (k : 0 < K) (m : 0 < P) :
    size K P ^ 2 * (P+K) = K*P := by
  rw [add_comm P K]
  exact size_sq k m

theorem capacity_bound (m : 0 < P) (l : 0 < A) (u : A ≤ B) (k : 0 < K)
    (a : 0 ≤ p) (b : p ≤ 1)
    (d : size K P = atWeight p (size A P) (size B P)) :
    K ≤ atWeight p A B := by
  have r := l.trans_le u
  have dl := size_pos l m
  have v := size_mono l u m
  have y := weighted_pos a b l.le r.le
  have e : size K P ^ 2 * (P+atWeight p A B) ≤ atWeight p A B * P := by
    rw [d]
    calc
      _ ≤ atWeight p (size A P ^ 2) (size B P ^ 2) *
          atWeight p (P+A) (P+B) := by
        rw [show atWeight p (P+A) (P+B) = P+atWeight p A B by unfold atWeight; ring]
        exact mul_le_mul_of_nonneg_right (squared a b v) (add_nonneg m.le y)
      _ ≤ _ := by
        have w := ordered_product a b (pow_le_pow_left₀ dl.le v 2) (show P + A ≤ P + B by linarith only [u])
        rw [scale_relation l m,scale_relation r m] at w
        exact w.trans_eq (by unfold atWeight; ring)
  have h : 0 < P - size K P ^ 2 := sub_pos.mpr (size_lt k m)
  apply le_of_mul_le_mul_left _ h
  linarith only [scale_relation k m,e]

#print axioms capacity_bound
#print axioms concave_loss
end
end Prophet58.Capacity
