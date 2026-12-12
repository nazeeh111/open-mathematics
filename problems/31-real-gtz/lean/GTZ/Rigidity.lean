import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Estimates for the local part of the argument. All bounds are over the reals. -/
noncomputable section
namespace GTZ

/-- Linear control of squared coordinates gives control of the magnitudes. -/
theorem active_estimate {x y t : ℝ} (hx : 3/5 < |x|) (hy : 3/5 < y)
    (h : |x^2 - y^2| ≤ 11 * t^2) : abs (|x| - y) ≤ 10 * t^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < |x| + y by linarith only [hx, hy])
  have hpos : 0 ≤ |x| + y := by linarith only [hx,hy]
  calc
    _ = abs (|x| - y) * abs (|x| + y) :=
      congrArg (fun z => abs (|x| - y) * z) (abs_of_nonneg hpos).symm
    _ = |x^2 - y^2| := (abs_mul _ _).symm.trans (congrArg abs
      ((mul_comm _ _).trans ((sq_sub_sq |x| y).symm.trans
        (congrArg (fun z => z - y^2) (sq_abs x)))))
    _ ≤ 11 * t^2 := h
    _ ≤ 10 * (|x| + y) * t^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hx,hy]) (sq_nonneg t)
    _ = _ := mul_right_comm _ _ _

theorem product_estimate {x y a b E : ℝ} (hx : abs (|x| - a) ≤ E)
    (hy : abs (|y| - b) ≤ E) (h₁ : |x| ≤ 1) (h₂ : |b| ≤ 1) :
    abs (|x*y| - a*b) ≤ 2*E :=
  have hE := (abs_nonneg _).trans hx
  calc
    _ = abs (|x| * (|y| - b) + (|x| - a) * b) :=
      congrArg abs (by rw [abs_mul]; ring)
    _ ≤ abs (|x| * (|y| - b)) + |(|x| - a)*b| := abs_add_le _ _
    _ = abs |x| * abs (|y| - b) + abs (|x| - a) * |b| := congrArg₂ (· + ·) (abs_mul _ _) (abs_mul _ _)
    _ ≤ 1 * E + E * 1 :=
      add_le_add (mul_le_mul ((abs_abs x).le.trans h₁) hy (abs_nonneg _) zero_le_one)
        (mul_le_mul hx h₂ (abs_nonneg _) hE)
    _ = _ := by ring

/-- Small perturbations on the real line can be read off from the change in magnitude. -/
theorem magnitude_change {x y : ℝ} (h : |y| ≤ |x|) :
    |y| = abs (|x| - |x-y|) := by
  rcases le_total 0 x with hp | hn
  · have hxy := sub_nonneg.mpr ((le_abs_self y).trans (h.trans (abs_of_nonneg hp).le))
    exact congrArg abs (by rw [abs_of_nonneg hp, abs_of_nonneg hxy, sub_sub_cancel])
  · have hxy := sub_nonpos.mpr ((neg_le_neg (h.trans (abs_of_nonpos hn).le)).trans'
        (neg_neg x).ge |>.trans (neg_abs_le y))
    exact (abs_neg y).symm.trans (congrArg abs (by rw [abs_of_nonpos hn, abs_of_nonpos hxy]; ring))

theorem small_change {x y z a b : ℝ} (h : |y| ≤ |x|) (hx : abs (|x|-z) ≤ a)
    (hd : abs (|x-y|-z) ≤ b) : |y| ≤ a + b :=
  calc
    _ = abs (|x| - |x-y|) := magnitude_change h
    _ ≤ abs (|x|-z) + abs (|x-y|-z) :=
      (abs_sub_le |x| z |x-y|).trans
        (add_le_add le_rfl (abs_sub_comm z |x-y|).le)
    _ ≤ _ := add_le_add hx hd

theorem small_cofactor {u v z E : ℝ} (h : |u-v| ≤ |u|)
    (hu : abs (|u|-z) ≤ 2*E) (hv : abs (|v|-z) ≤ 2*E) :
    |u-v| ≤ 4*E :=
  (small_change h hu ((sub_sub_cancel u v).symm ▸ hv)).trans (by linarith)

theorem small_entry {u v x z E : ℝ} (h : |v*x| ≤ |u|) (hv : 3/5 ≤ |v|)
    (hu : abs (|u|-z) ≤ 2*E) (hd : abs (|u-v*x|-z) ≤ E) :
    |x| ≤ 5*E :=
  have h₁ := mul_le_mul_of_nonneg_right hv (abs_nonneg x)
  have h₂ := h₁.trans ((abs_mul v x).symm.le.trans (small_change h hu hd))
  by linarith only [h₂]

theorem bounded_term {a b u : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ u) :
    |a*b| ≤ u :=
  (abs_mul a b).le.trans ((mul_le_mul_of_nonneg_right ha (abs_nonneg b)).trans
    ((one_mul _).le.trans hb))

theorem two_small {a b c d E : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 5*E) (hc : |c| ≤ 1) (hd : |d| ≤ 5*E) :
    |a*b-c*d| ≤ 10*E :=
  (abs_sub _ _).trans ((add_le_add (bounded_term ha hb) (bounded_term hc hd)).trans
    (by linarith))

theorem small_determinant {a b c d e f E : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 10*E) (hc : |c| ≤ 1) (hd : |d| ≤ 10*E)
    (he : |e| ≤ 1) (hf : |f| ≤ 10*E) :
    |a*b + c*d + e*f| ≤ 30*E :=
  (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (bounded_term ha hb) (bounded_term hc hd)))
    (bounded_term he hf)).trans (by linarith))

theorem vanish {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1/400) (h : t ≤ 30*(10*t^2)) :
    t = 0 := by
  nlinarith only [ht, h, mul_le_mul_of_nonneg_left hs ht]

end GTZ
