import Equality

/-! From a rowwise distance-to-interval bound to a bound on imbalance. -/

namespace Balance.Blocks
open Finset

def gap (a d : ℤ) : ℤ := max (a - d) 0 + max (d - a - 2) 0

theorem nonneg (a d : ℤ) : 0 ≤ gap a d := by unfold gap; omega

theorem penalty (P : Layout n) (hn : n % 3 = 1) (i j : Fin n) :
    slack (P.centered i j) = 6 * (2 * max (low n - P.D i j) 0 +
        max (P.D i j - low n - 2) 0) := by
  obtain ⟨e, k, hk⟩ := low_arith hn
  obtain ⟨z, hz⟩ := P.even_distance i j
  unfold slack Layout.centered
  rw [abs_eq_max_neg]
  omega

theorem even_gap (P : Layout 88) (i j : Fin 88) :
    gap 2610 (P.D i j) = 2 * (gap 2610 (P.D i j) / 2) := by
  obtain ⟨z, hz⟩ := P.even_distance i j
  unfold gap
  omega

def rowGap (P : Layout 88) (i : Fin 88) : ℤ :=
  ∑ j, if j = i then 0 else gap 2610 (P.D i j)

def rowCost (P : Layout 88) (i : Fin 88) : ℤ :=
  ∑ j, if j = i then 0 else |P.centered i j|

theorem rounded (P : Layout 88) (i : Fin 88) (h : 116 < rowGap P i) :
    118 ≤ rowGap P i := by
  let f := fun j : Fin 88 => if j = i then 0 else gap 2610 (P.D i j) / 2
  have he : rowGap P i = 2 * ∑ j, f j := by
    rw [rowGap, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp [f]
    split
    · simp
    · exact even_gap P i j
  omega

theorem multiple_four (P : Layout 88) (i : Fin 88) :
    ∃ k : ℤ, rowCost P i = 4 * k := by
  let f := fun j : Fin 88 => if j = i then 0 else max (-P.centered i j) 0 / 2
  refine ⟨∑ j, f j, ?_⟩
  have ht := P.centered_off i
  conv_lhs => rw [← sub_zero (rowCost P i), ← ht, rowCost, ← sum_sub_distrib]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp [f]
  split
  · simp
  · obtain ⟨z, hz⟩ := P.even_distance i j
    rw [abs_eq_max_neg]
    unfold Layout.centered
    norm_num
    omega

theorem row_bound (P : Layout 88) (i : Fin 88) (h : 116 < rowGap P i) :
    532 ≤ rowCost P i := by
  have hq := rounded P i h
  obtain ⟨k, hk⟩ := multiple_four P i
  let diff := fun j : Fin 88 =>
    (if j = i then (0 : ℤ) else |P.centered i j|) -
    3 * (if j = i then 0 else gap 2610 (P.D i j)) -
    (if j = i then 0 else 2)
  have hd (j : Fin 88) : 0 ≤ diff j ∧ (diff j = 0 →
      (if j = i then 0 else P.centered i j) ≤ (if j = i then 0 else -2)) := by
    obtain ⟨z, hz⟩ := P.even_distance i j
    dsimp [diff]
    split
    · simp
    · rw [abs_eq_max_neg]
      unfold gap Layout.centered
      norm_num
      omega
  have cnt (a : ℤ) : (∑ j : Fin 88, if j = i then 0 else a) = 87 * a := by
    have hh (j : Fin 88) :
        (if j = i then 0 else a) = a - (if j = i then a else 0) := by
      split <;> simp
    simp_rw [hh, sum_sub_distrib]
    simp
    ring
  have hs : (∑ j, diff j) = rowCost P i - 3 * rowGap P i - 87 * 2 := by
    dsimp [diff, rowCost, rowGap]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, cnt]
    norm_num
  have pos : 0 < ∑ j, diff j := by
    have hn : ∀ j ∈ univ, 0 ≤ diff j := fun j _ => (hd j).1
    apply lt_of_le_of_ne (sum_nonneg hn)
    intro he
    have hz := (sum_eq_zero_iff_of_nonneg hn).mp he.symm
    have hc := sum_le_sum fun j hj => (hd j).2 (hz j hj)
    rw [P.centered_off, cnt] at hc
    norm_num at hc
  omega

/-- The finite input concerns only the pairs with one row in each half. -/
def cross (i j : Fin 88) : Prop := (i.val < 44 ∧ 44 ≤ j.val) ∨ (j.val < 44 ∧ 44 ≤ i.val)

instance (i j : Fin 88) : Decidable (cross i j) := by unfold cross; infer_instance

theorem imbalance_of_cross (P : Layout 88)
    (h : ∀ i, 116 < ∑ j, if cross i j then gap 2610 (P.D i j) else 0) :
    (23408 : ℚ) / 3 ≤ P.imbalance := by
  have ht : 88 * 532 ≤ 2 * P.triple := by
    have cnt : (∑ _ : Fin 88, (532 : ℤ)) = 88 * 532 := by simp
    rw [← P.off_abs, ← cnt]
    refine sum_le_sum fun i _ => row_bound P i (lt_of_lt_of_le (h i) ?_)
    refine sum_le_sum fun j _ => ?_
    by_cases hx : cross i j
    · have hne : j ≠ i := by unfold cross at hx; intro e; subst j; omega
      rw [if_pos hx, if_neg hne]
    · rw [if_neg hx]
      split
      · exact le_rfl
      · exact nonneg _ _
  have hint : 23408 ≤ P.triple := by omega
  have hrat : (23408 : ℚ) ≤ (P.triple : ℚ) := by exact_mod_cast hint
  unfold Layout.imbalance
  linarith

end Balance.Blocks
