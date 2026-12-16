import Williams

/-! A two-ratio test which is uniform in the rank deleted from each
column. The estimates apply to the unreordered ranks before invoking
the Latin property. As in Compression.lean, inside includes zero. -/

namespace Balance.Fold
open Finset
variable {p : ℕ} [NeZero p]

private lemma triple_coord (b : ℕ) (hb : 2*b < p) (x : Fin p) (hx : x.val ≤ b) :
    (stretch 3 x).val = if 3*x.val < p then 3*x.val else 3*x.val-p := by
  have e := residue_val p (3*x.val)
  unfold stretch
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
  · have h : 3*(x.val : ℤ) ≡ 3*(x.val : ℤ)-p [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    change _ % _ = _ % _ at h
    rw [h, Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

private lemma neg_double (b : ℕ) (hb : 2*b < p) (x : Fin p) (hx : x.val ≤ b) :
    (stretch (-2) x).val = if x.val = 0 then 0 else p-2*x.val := by
  have e := residue_val p (-2*x.val)
  unfold stretch
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
  · have h : -2*(x.val : ℤ) ≡ (p : ℤ)-2*x.val [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by ring⟩
    change _ % _ = _ % _ at h
    rw [h, Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

private lemma hits_three (hp : p % 6 = 5) (b : ℕ) (hb : 2*b < p) (x : Fin p) :
    inside b x * inside b (stretch 3 x) =
      inside (b/3) x + (inside b x - inside (min b (p/3)) x) := by
  by_cases h : x.val ≤ b
  · have h3 : (stretch 3 x).val ≤ b ↔ x.val ≤ b/3 ∨ p/3 < x.val := by
      rw [triple_coord b hb x h]
      split <;> omega
    unfold inside
    simp only [h, if_true, one_mul, h3, le_min_iff, true_and]
    split_ifs <;> omega
  · simp [inside, h, show ¬x.val ≤ b/3 by omega]

private lemma hits_neg_two (b : ℕ) (hb : 2*b < p) (x : Fin p) :
    inside b x * inside b (stretch (-2) x) =
      inside 0 x + (inside b x - inside (min b ((p-b-1)/2)) x) := by
  by_cases h : x.val ≤ b
  · unfold inside
    rw [if_pos h, one_mul, neg_double b hb x h]
    split_ifs <;> omega
  · simp [inside, h, show ¬x.val ≤ 0 by omega]

lemma reduced_three (hp : p % 6 = 5) (b : ℕ) (hb : 2*b < p) :
    3*reducedSum p b 3 = 2*((p : ℤ)^2-1) -
      12*((min b (p/3) : ℕ) - ((b/3 : ℕ) : ℤ)) := by
  have raw : 3*rawSum p b 3 = 2*((p : ℤ)^2-1) := by
    exact raw_generic b 3 (slope_two hp) (slope_three hp)
      (by rw [show (1:ℤ)+3=4 by decide]; exact slope_four hp)
      (by rw [show (1:ℤ)-3= -2 by decide]; exact slope_minus (slope_two hp))
  rw [compression b hb (slope_three hp)]
  simp_rw [hits_three hp b hb]
  rw [sum_add_distrib, sum_sub_distrib, inside_sum (b/3) (by omega),
    inside_sum b (by omega), inside_sum (min b (p/3)) (by omega)]
  linarith

lemma reduced_neg_two (hp : p % 6 = 5) (b : ℕ) (hb : 2*b < p) :
    3*reducedSum p b (-2) = 2*((p : ℤ)^2-1) -
      12*(min b ((p-b-1)/2) : ℕ) := by
  have raw : 3*rawSum p b (-2) = 2*((p : ℤ)^2-1) := by
    exact raw_generic b (-2) (slope_two hp) (slope_minus (slope_two hp))
      (by rw [show (1:ℤ)+ -2= -1 by decide]; exact slope_minus (slope_one p))
      (by rw [show (1:ℤ)- -2=3 by decide]; exact slope_three hp)
  rw [compression b hb (slope_minus (slope_two hp))]
  simp_rw [hits_neg_two b hb]
  rw [sum_add_distrib, sum_sub_distrib, inside_sum 0 (by omega), inside_sum b (by omega),
    inside_sum (min b ((p-b-1)/2)) (by omega), Nat.cast_zero]
  linarith

theorem mixed_margin (hp : p % 6 = 5) (b : ℕ) (hb : 2*b < p) :
    2*((p : ℤ)^2-13) ≤
      3 * (3 * reducedSum p b 3 - 2 * reducedSum p b (-2)) := by
  have coeff : 3*((min b (p/3) : ℕ) - ((b/3 : ℕ) : ℤ)) -
      2*(min b ((p-b-1)/2) : ℕ) ≤ 2 := by omega
  linarith only [reduced_three hp b hb, reduced_neg_two hp b hb, coeff]

end Balance.Fold
