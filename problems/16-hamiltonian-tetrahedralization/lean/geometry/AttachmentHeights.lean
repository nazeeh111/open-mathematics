import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Real projective height comparisons for polygonal-stars.tex.
Coordinates are in the separating plane. Reciprocal heights have
had the affine function of the base polygon subtracted. The old
apex points in the positive vertical direction. No general position
assumption is made on the remaining spatial heights.
-/

noncomputable section
namespace AttachmentHeights

abbrev Point := ℝ × ℝ

def area (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def chord (a b : Point) (t : ℝ) : Point :=
  ((1-t)*a.1 + t*b.1, (1-t)*a.2 + t*b.2)

/-- The segment by meets the relative interior of the vertical
half-strip above qx, strictly above the old segment qx. -/
def Crosses (q b x y : Point) (hq hb : ℝ) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
    chord q x s = chord b y t ∧ (1-s)*hq < (1-t)*hb

theorem strict_exchange (q b x y : Point) (hq hb : ℝ)
    (r : 0 < area q b x) (s : 0 < area q b y)
    (t : 0 < area x y q) (u : 0 < area x y b)
    (h : hq * area x y b < hb * area x y q) :
    Crosses q b x y hq hb := by
  let A := area x y b
  let B := area x y q
  let C := area q b y
  let D := area q b x
  let T := A + C
  have eq : T = B + D := by unfold T A B C D area; ring
  have ht : 0 < T := add_pos u s
  have ca : 1 - C / T = A / T := by
    apply (eq_div_iff ht.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ ht.ne']
    exact add_sub_cancel_right _ _
  have db : 1 - D / T = B / T := by
    apply (eq_div_iff ht.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ ht.ne', eq]
    exact add_sub_cancel_right _ _
  refine ⟨C/T, D/T, div_pos s ht, (div_lt_one ht).2 (lt_add_of_pos_left C u),
    div_pos r ht, (div_lt_one ht).2 ?_, ?_, ?_⟩
  · rw [eq]
    exact lt_add_of_pos_left D t
  · apply Prod.ext
    · change (1 - C / T) * q.1 + C / T * x.1 = (1 - D / T) * b.1 + D / T * y.1
      rw [ca, db, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_mul_eq_mul_div, ← add_div, ← add_div]
      congr 1
      unfold A B C D area
      ring
    · change (1 - C / T) * q.2 + C / T * x.2 = (1 - D / T) * b.2 + D / T * y.2
      rw [ca, db, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_mul_eq_mul_div, ← add_div, ← add_div]
      congr 1
      unfold A B C D area
      ring
  · rw [ca, db, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm A,
      mul_comm B]
    exact (div_lt_div_iff_of_pos_right ht).mpr h

theorem planar_relation (a b c x : Point) (L : Point → ℝ)
    (linear : ∃ i j k, ∀ z, L z = i*z.1 + j*z.2 + k) (atb : L b = 0) :
    area b c x * L a = area b a x * L c + area b c a * L x := by
  obtain ⟨i,j,k,f⟩ := linear
  have e : area b c x * (L a - L b) =
      area b a x * (L c - L b) + area b c a * (L x - L b) := by
    simp only [f, area]
    ring
  simpa only [atb, sub_zero] using e

/-- A line cannot separate the two tips in the wrong direction.
The strictly negative test at the first gap is enough. -/
theorem alternating (a b c x : Point) (L : Point → ℝ)
    (linear : ∃ i j k, ∀ z, L z = i*z.1 + j*z.2 + k)
    (h : L b = 0) (gap : L x < 0)
    (hca : 0 < area b c a) (hcx : 0 < area b c x) (hax : 0 < area b a x) :
    L a < 0 ∨ 0 < L c := by
  by_cases hc : 0 < L c
  · exact .inr hc
  left
  by_contra ha
  have tmp := planar_relation a b c x L linear h
  have nonneg := mul_nonneg hcx.le (le_of_not_gt ha)
  rw [tmp] at nonneg
  exact (not_lt_of_ge nonneg) (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos hax.le (le_of_not_gt hc)) (mul_neg_of_pos_of_neg hca gap))

/-- The first gap is xy between a,b and the next is uv between
b,c. Suppose the two lifts along each gap are coplanar. Then one
of a,c as apex admits the required strict exchange at b. -/
theorem consecutive_gaps (a b c x y u v : Point) (ha hb hc : ℝ)
    (pos : 0 < hb)
    (hca : 0 < area b c a) (hcx : 0 < area b c x) (hax : 0 < area b a x)
    (hxy : 0 < area x y b) (huv : 0 < area u v b) (hx : 0 < area u v x)
    (e : ha * area x y b = hb * area x y a)
    (f : hc * area u v b = hb * area u v c) :
    ha * area u v b < hb * area u v a ∨ hc * area x y b < hb * area x y c := by
  let M := area u v b
  let N := area x y b
  let L := fun z => area x y z * M - area u v z * N
  have linear : ∃ i j k, ∀ z : Point, L z = i*z.1 + j*z.2 + k := by
    refine ⟨(x.2-y.2)*M-(u.2-v.2)*N, (y.1-x.1)*M-(v.1-u.1)*N,
      L (0,0), ?_⟩
    intro z
    simp only [L, area]
    ring
  have atx : L x < 0 := by
    have z : area x y x = 0 := by unfold area; ring
    dsimp only [L]
    rw [z, zero_mul, zero_sub]
    exact neg_lt_zero.mpr (mul_pos hx hxy)
  have atb : L b = 0 := sub_eq_zero.mpr (mul_comm _ _)
  rcases alternating a b c x L linear atb atx hca hcx hax with l | r
  · left
    have id : (ha*M - hb*area u v a)*N = hb*L a := by
      dsimp only [L]
      have g : ha*N = hb*area x y a := e
      linear_combination M * g
    apply sub_neg.mp
    apply lt_of_mul_lt_mul_right _ hxy.le
    change (ha*M - hb*area u v a)*N < 0*N
    rw [id, zero_mul]
    exact mul_neg_of_pos_of_neg pos l
  · right
    have id : (hb*area x y c - hc*N)*M = hb*L c := by
      dsimp only [L]
      have g : hc*M = hb*area u v c := f
      linear_combination -N * g
    apply sub_pos.mp
    apply lt_of_mul_lt_mul_right _ huv.le
    change 0*M < (hb*area x y c - hc*N)*M
    rw [id, zero_mul]
    exact mul_pos pos r

#print axioms strict_exchange
#print axioms planar_relation
#print axioms alternating
#print axioms consecutive_gaps
end AttachmentHeights
