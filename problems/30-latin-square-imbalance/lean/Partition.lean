import Frame

/-! # Testing a balanced partition of the rows

For each part use the indicator multiplied by the number of parts,
then subtract one. The sum over a cut is an integral discrepancy.
A partition is tested on an arbitrary Latin square, with no group
hypotheses. All distances are in the original column order.
-/

open Finset
namespace Balance.Partition
open Frame
variable {n m : ℕ}

/-- The scaled deviation, with the diagonal omitted. -/
def residual (P : Layout n) (i j : Fin n) :=
  if j = i then (0 : ℤ) else P.centered i j

/-- The signed sum over any set of ordered pairs has absolute value
at most three times the unordered imbalance. -/
theorem selection (P : Layout n) (S : Fin n → Fin n → Prop) [DecidableRel S] :
    |∑ i, ∑ j, if S i j then residual P i j else 0| ≤ P.triple := by
  have z : (∑ i, ∑ j, residual P i j) = 0 := by
    simp only [residual, P.centered_off, sum_const_zero]
  have e : (∑ i, ∑ j, |residual P i j|) = 2 * P.triple := by
    simpa only [residual, apply_ite abs, abs_zero] using P.off_abs
  have lo (i j : Fin n) :
      residual P i j - 2 * (if S i j then residual P i j else 0) ≤ |residual P i j| := by
    rw [abs_eq_max_neg]
    split <;> omega
  have hi (i j : Fin n) :
      2 * (if S i j then residual P i j else 0) - residual P i j ≤ |residual P i j| := by
    rw [abs_eq_max_neg]
    split <;> omega
  have l := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => lo i j
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hi i j
  simp only [sum_sub_distrib, ← mul_sum, z, e] at l h
  rw [abs_eq_max_neg]
  omega

/-- Number of parts times membership, centered at one. -/
def mark (f : Fin n → Fin m) (a : Fin m) (i : Fin n) : ℤ :=
  (if f i = a then (m : ℤ) else 0) - 1

def Balanced (f : Fin n → Fin m) :=
  ∀ a, m * #{i | f i = a} = n

lemma zero_total (f : Fin n → Fin m) (h : Balanced f) (a : Fin m) :
    ∑ i, mark f a i = 0 := by
  unfold mark
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const]
  simp only [nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one]
  have ha : (m : ℤ) * (#{i | f i = a} : ℕ) = n := by exact_mod_cast h a
  rw [mul_comm] at ha
  rw [ha, sub_self]

private lemma marks (f : Fin n → Fin m) (i j : Fin n) :
    (∑ a, mark f a i * mark f a j) =
      (if f i = f j then (m:ℤ)^2 else 0) - m := by
  have h : (∑ a, mark f a j) = 0 := by simp [mark, sum_sub_distrib]
  have e (a : Fin m) : mark f a i * mark f a j =
      (if f i = a then (m:ℤ)*mark f a j else 0) - mark f a j := by
    by_cases t : f i = a <;> simp [mark, t]
    ring
  simp_rw [e, sum_sub_distrib, h, sub_zero]
  rw [sum_ite_eq, if_pos (mem_univ _)]
  unfold mark
  by_cases t : f i = f j
  · simp [t]; ring
  · simp [t, Ne.symm t]

private lemma by_vector (P : Layout n) (x : Vec n) (hx : ∑ i, x i = 0) :
    3 * (∑ s, form (coords P s) x x) +
      (∑ i, ∑ j, residual P i j * x i * x j) =
        (n:ℤ)*(n+1) * normSq x := by
  rw [all_forms]
  have pair (i j : Fin n) :
      3 * (-(P.D i j)*x i*x j) + residual P i j*x i*x j =
      (if j = i then (n:ℤ)*(n+1)*x i^2 else 0) -
      (n:ℤ)*(n+1)*x i*x j := by
    by_cases hij : j = i
    · subst j
      simp [residual]; ring
    · simp only [residual, Layout.centered, if_neg hij]
      ring
  simp only [mul_sum, ← sum_add_distrib, pair]
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum,
    hx, mul_zero, sum_const_zero, sub_zero, normSq]

def energy (P : Layout n) (f : Fin n → Fin m) : ℤ :=
  ∑ a, ∑ s, ∑ k, (∑ i, left (coords P s) k i * mark f a i)^2

def internal (P : Layout n) (f : Fin n → Fin m) : ℤ :=
  ∑ i, ∑ j, if f i = f j then residual P i j else 0

private lemma internal_eq (P : Layout n) (f : Fin n → Fin m) :
    (∑ a, ∑ i, ∑ j, residual P i j * mark f a i * mark f a j) =
      (m:ℤ)^2 * internal P f := by
  have row (i : Fin n) : (∑ j, residual P i j) = 0 := P.centered_off i
  rw [sum_comm]
  unfold internal
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have step (j : Fin n) : (∑ a, residual P i j * mark f a i * mark f a j) =
      (m:ℤ)^2 * (if f i = f j then residual P i j else 0) -
        (m:ℤ) * residual P i j := by
    simp only [mul_assoc, ← mul_sum, marks]
    split <;> ring
  simp_rw [step, sum_sub_distrib, ← mul_sum, row, mul_zero, sub_zero]

/-- The identity for ordered distances within the parts.
Dividing by three and by the square of the number of parts
recovers the usual normalization of the variance. -/
theorem identity (P : Layout n) (f : Fin n → Fin m) (h : Balanced f) :
    (m:ℤ)^2 * internal P f =
      (n:ℤ)^2*(n+1)*m*(m-1) - 6*energy P f := by
  have total : (∑ a, normSq (mark f a)) = (n:ℤ)*m*(m-1) := by
    unfold normSq
    rw [sum_comm]
    simp only [sq, marks, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have cut (a : Fin m) (s : Fin n) :
      form (coords P s) (mark f a) (mark f a) =
        ∑ k, 2 * (∑ i, left (coords P s) k i * mark f a i)^2 :=
    cuts _ _ (zero_total f h a)
  have ev := sum_congr (s₁ := univ) rfl fun a _ => by_vector P (mark f a) (zero_total f h a)
  simp only [cut, sum_add_distrib, ← mul_sum, internal_eq, total] at ev
  unfold energy
  linarith

/-- The two-sided partition test, in integral normalization. -/
theorem bound (P : Layout n) (f : Fin n → Fin m) (h : Balanced f) :
    |(n:ℤ)^2*(n+1)*m*(m-1) - 6*energy P f| ≤ (m:ℤ)^2 * P.triple := by
  have raw : |internal P f| ≤ P.triple := selection P (fun i j => f i = f j)
  rw [abs_eq_max_neg, max_le_iff] at raw
  rw [← identity P f h, abs_eq_max_neg, max_le_iff, ← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left raw.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left raw.2 (sq_nonneg _)⟩

end Balance.Partition
