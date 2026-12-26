import Legendre

/-! The integral short-vector obstruction, before the finite divisor tests. -/
namespace Legendre.Short
open Finset
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [Fintype G]

def conv (f v : G → ℤ) (i : G) : ℤ := ∑ j, f j * v (i-j)

def energy (f : G → ℤ) : ℤ := ∑ j, f j ^ 2

def mass (f : G → ℤ) : ℤ := ∑ j, |f j|

def weight (v : G → ℤ) : ℤ := ∑ j, v j % 2

theorem exchange (f v : G → ℤ) : conv f v = conv v f := by
  funext i
  unfold conv
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addLeft i)) _ _ ?_
  intro j
  simp [sub_eq_add_neg, mul_comm]

private theorem inner (v : G → ℤ) (j k : G) :
    (∑ i, v (i-j) * v (i-k)) = corr v (j-k) := by
  refine (Equiv.sum_comp (Equiv.addRight j)
    (fun i => v (i-j) * v (i-k))).symm.trans ?_
  simp [corr, sub_eq_add_neg, add_assoc]

theorem form (f v : G → ℤ) :
    energy (conv f v) = ∑ j, ∑ k, f j * f k * corr v (j-k) := by
  calc
    _ = ∑ i, ∑ j, ∑ k, f j * f k * (v (i-j) * v (i-k)) := by
      unfold energy conv
      apply sum_congr rfl
      intro i _
      rw [sq, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by rw [← mul_sum, inner]

private theorem upper (v : G → ℤ) (s : G) :
    |corr v s| ≤ energy v := by
  have a : (∑ i, v (i+s)^2) = energy v :=
    Equiv.sum_comp (Equiv.addRight s) (fun i => v i ^ 2)
  have b : (∑ i, (v i + v (i+s))^2) ≥ 0 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have c : (∑ i, (v i - v (i+s))^2) ≥ 0 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp only [add_sq, sub_sq, sum_add_distrib, sum_sub_distrib,
    mul_assoc, ← mul_sum, a] at b c
  unfold corr
  unfold energy at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bound (x v : G → ℤ) :
    energy (conv x v) ≤ mass x ^ 2 * energy v := by
  rw [form]
  calc
    _ ≤ ∑ j, ∑ k, |x j| * |x k| * energy v := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro k _
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (upper v _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by
      simp only [← sum_mul, ← mul_sum, mass, sq]

omit [AddCommGroup G] in
theorem weight_le (v : G → ℤ) : weight v ≤ energy v := by
  apply sum_le_sum
  intro i _
  by_cases h : v i = 0
  · simp [h]
  · have q := sq_pos_of_ne_zero h
    omega

theorem identity [DecidableEq G] (x y v : G → ℤ) (m : ℤ)
    (rule : ∀ s, corr x s + corr y s = (if s = 0 then 334 else 0) - m)
    (zero : ∑ i, v i = 0) :
    energy (conv x v) + energy (conv y v) = 334 * energy v := by
  rw [exchange x, exchange y, form, form]
  calc
    _ = ∑ j, ∑ k, ((if j = k then 334 * v j ^ 2 else 0) - v j * v k * m) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [← mul_add, rule]
      simp only [sub_eq_zero]
      by_cases h : j=k
      · subst k
        simp only [if_true]
        ring
      · simp only [if_neg h]
        ring
    _ = _ := by
      simp [sum_sub_distrib, ← sum_mul, ← mul_sum, zero, energy]

theorem parity (x y v : G → ℤ)
    (odd : ∀ i, (x i + y i) % 2 = 1) (zero : ∑ i, v i = 0) (i : G) :
    conv y v i % 2 = conv x v i % 2 := by
  let z := fun j => (x j + y j) / 2
  have hz : (∑ j, v (i-j)) = 0 := by
    have q := Equiv.sum_comp ((Equiv.neg G).trans (Equiv.addLeft i)) v
    simpa [sub_eq_add_neg] using q.trans zero
  have step : conv x v i + conv y v i = 2 * ∑ j, z j * v (i-j) := by
    have f : ∀ j, x j + y j = 2 * z j + 1 := by
      intro j
      have a := odd j
      unfold z
      omega
    calc
      _ = ∑ j, (2 * (z j * v (i-j)) + v (i-j)) := by
        unfold conv
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [← add_mul, f]; ring
      _ = _ := by rw [sum_add_distrib, hz, add_zero, ← mul_sum]
  omega

theorem obstruction [DecidableEq G] (x y v : G → ℤ) (m : ℤ)
    (rule : ∀ s, corr x s + corr y s = (if s = 0 then 334 else 0) - m)
    (zero : ∑ i, v i = 0) (small : mass x ≤ 7) :
    285 * weight v ≤ energy (conv y v) := by
  have t := identity x y v m rule zero
  have w := weight_le v
  have r := bound x v
  have n : 0 ≤ mass x := sum_nonneg fun _ _ => abs_nonneg _
  have e : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  have c : mass x ^ 2 ≤ 49 := by nlinarith
  have d := mul_le_mul_of_nonneg_right c e
  linarith

theorem half_rule [DecidableEq G] {a b : ZMod 333 → ℤ} (H : IsPair a b)
    (π : ZMod 333 →+ G) (m : ℕ)
    (fib : ∀ s, (univ.filter fun i => π i = s).card = m)
    (x y : G → ℤ) (left : ∀ i, project π a i = x i + y i)
    (right : ∀ i, project π b i = x i - y i) (s : G) :
    corr x s + corr y s = (if s = 0 then 334 else 0) - (m:ℤ) := by
  have eqn : corr (project π a) s + corr (project π b) s =
      2 * (corr x s + corr y s) := by
    unfold corr
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by rw [left,left,right,right]; ring
  have c := compression H π m fib s
  rw [eqn] at c
  split_ifs at * <;> linarith

end Legendre.Short
