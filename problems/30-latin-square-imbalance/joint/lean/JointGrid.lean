import Fold

/- The four directions and the full main-term cancellation, on the
   grid of denominator 3*s. Values of J - 1/6 are scaled by 54*s^2. -/
namespace Balance.Joint
open Finset Fold

def code (a b : Fin 3) (j : Fin 4) : Fin 3 :=
  if j = 0 then a else if j = 1 then b else
    if j = 2 then a+b else a+2*b

def weight (j : Fin 3) : ℤ := 6*j.val*(3-(j.val : ℤ))-9

theorem directions : ∀ a b : Fin 3,
    (∑ j : Fin 4, weight (code a b j)) =
    if a = 0 ∧ b = 0 then -36 else 0 := by
  intro a b
  rw [Fin.sum_univ_four]
  revert a b
  decide +kernel

-- Power sums as in the earlier denominator-four calculation.
private theorem moments (n : ℕ) :
    2*(∑ x ∈ range n, (x : ℤ)) = n*((n : ℤ)-1) ∧
    6*(∑ x ∈ range n, (x : ℤ)^2) = n*((n : ℤ)-1)*(2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [ih.1, ih.2]

variable (s : ℕ)

def grid3 (r : ℤ) : ℤ := ∑ x : Fin s, Q (3*s) (3*(x.val : ℤ)+r)

theorem grid_sum (r : ℤ) (h : 0 ≤ r) (ht : r ≤ 2) :
    6 * grid3 s r = 9*(s : ℤ)^3 + s*(6*r*(3-r)-9) := by
  unfold grid3
  rw [Fin.sum_univ_eq_sum_range (fun x => Q (3*s) (3*(x : ℤ)+r))]
  have e : ∀ x ∈ range s, Q (3*s) (3*(x : ℤ)+r) =
      (9*s-6*r)*(x : ℤ)-9*(x : ℤ)^2+(3*s*r-r^2) := by
    intro x hx
    have := mem_range.mp hx
    rw [q_closed (by omega) (by omega)]
    ring
  rw [sum_congr rfl e]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  obtain ⟨ha,hb⟩ := moments s
  linear_combination (27*s-18*r)*ha - 9*hb

theorem grid_reindex [NeZero s] {d : ℤ} (hd : InvertibleSlope s d) (t : ℤ) :
    (∑ v : Fin s, Q (3*s) (3*(d*v.val)+t)) = grid3 s (t%3) := by
  refine Fintype.sum_bijective _ (affine_bij s hd (t/3)) _ _ ?_
  intro v
  dsimp
  apply q_congr
  have e := (residue_congr s (d*v.val+t/3)).symm
  rw [Int.modEq_iff_dvd] at e ⊢
  obtain ⟨z, hz⟩ := e
  have he : t%3+3*(t/3)=t := by omega
  exact ⟨z, by linear_combination 3*hz + he⟩

theorem weight_scale (hs : (s : ℤ) % 3 ≠ 0) (j : Fin 3) :
    let r := ((j.val : ℤ)*s)%3
    6*r*(3-r)-9 = weight j := by
  dsimp [weight]
  rw [Int.mul_emod]
  have ht : (s : ℤ)%3 = 1 ∨ (s : ℤ)%3 = 2 := by omega
  have hj : (j.val : ℤ) = 0 ∨ (j.val : ℤ) = 1 ∨ (j.val : ℤ) = 2 := by omega
  rcases ht with h|h <;> rcases hj with g|g|g <;> rw [h,g] <;> norm_num

def term (d : ℤ) (j : Fin 3) (v : Fin s) : ℤ :=
  6*Q (3*s) (3*(d*v.val)+j.val*s) - 9*(s : ℤ)^2

variable [NeZero s]

theorem at_zero (d : ℤ) (j : Fin 3) :
    term s d j 0 = (s : ℤ)^2 * weight j := by
  simp only [term, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, weight]
  have hj : (j.val : ℤ) ≤ 3 := by omega
  have hl : (0 : ℤ) ≤ j.val*s := by exact mul_nonneg (by omega) (by omega)
  rw [q_closed hl (mul_le_mul_of_nonneg_right hj (by omega))]
  ring

def off (d : ℤ) (j : Fin 3) : ℤ :=
  (∑ v : Fin s, term s d j v) - term s d j 0

theorem off_unit {d : ℤ} (hd : InvertibleSlope s d)
    (hs : (s : ℤ)%3 ≠ 0) (j : Fin 3) :
    off s d j = (s : ℤ)*(1-s)*weight j := by
  unfold off
  rw [at_zero]
  simp only [term, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [grid_reindex s hd, grid_sum s _ (by omega) (by omega), weight_scale s hs j]
  ring

theorem off_zero (j : Fin 3) :
    off s 0 j = (s : ℤ)^2*(s-1)*weight j := by
  have h (v : Fin s) : term s 0 j v = term s 0 j 0 := by simp [term]
  unfold off
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, at_zero]
  ring

theorem main_unit {d : ℤ} (hd : InvertibleSlope s d)
    (hs : (s : ℤ)%3 ≠ 0) (a b : Fin 3) :
    (∑ j : Fin 4, off s d (code a b j)) =
      if a = 0 ∧ b = 0 then 36*(s : ℤ)*(s-1) else 0 := by
  simp only [off_unit s hd hs, ← mul_sum, directions]
  split <;> ring

theorem main_zero (a b : Fin 3) (h : ¬(a = 0 ∧ b = 0)) :
    (∑ j : Fin 4, off s 0 (code a b j)) = 0 := by
  simp only [off_zero, ← mul_sum, directions, if_neg h, mul_zero]

#print axioms directions
#print axioms grid_sum
#print axioms grid_reindex
#print axioms weight_scale
#print axioms at_zero
#print axioms off_unit
#print axioms off_zero
#print axioms main_unit
#print axioms main_zero

end Balance.Joint
