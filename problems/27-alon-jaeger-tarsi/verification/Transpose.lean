import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# A squarefree coefficient for the transposed system

A selected copy of a column gets its own binary variable. On
transposing, the squarefree coefficient differs by the product
of the row factorials. No row symmetry is assumed.
-/

noncomputable section

namespace AJT.WangYang

open MvPolynomial Finset

variable {I J K : Type} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- The squarefree multidegree of a finite set of variables. -/
def bits (s : Finset J) : J →₀ ℕ := ∑ j ∈ s, Finsupp.single j 1

omit [Fintype J] in
theorem bits_at (s : Finset J) (j : J) :
    bits s j = if j ∈ s then 1 else 0 := by
  classical
  simp [bits, Finsupp.finset_sum_apply, Finsupp.single_apply, eq_comm]

omit [Fintype J] in
theorem bits_insert {s : Finset J} {x : J} (hx : x ∉ s) :
    bits (insert x s) = Finsupp.single x 1 + bits s := by
  unfold bits
  rw [sum_insert hx]

omit [Fintype J] in
theorem bits_erase {s : Finset J} {x : J} (hx : x ∈ s) :
    bits s - Finsupp.single x 1 = bits (s.erase x) := by
  have h := bits_insert (s := s.erase x) (x := x) (by simp)
  rw [insert_erase hx] at h
  rw [h, add_tsub_cancel_left]

def lin (v : J → K) : MvPolynomial J K := ∑ j, C (v j) * X j

theorem lin_coeff (v : J → K) (P : MvPolynomial J K) (e : J →₀ ℕ) :
    coeff e (lin v * P) = ∑ j, v j *
      (if e j = 0 then 0 else coeff (e - Finsupp.single j 1) P) := by
  rw [lin, Finset.sum_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, coeff_C_mul, coeff_X_mul']
  simp only [Finsupp.mem_support_iff, ne_eq, ite_not]

theorem select (v : J → K) (P : MvPolynomial J K) (s : Finset J) :
    coeff (bits s) (lin v * P) = ∑ j ∈ s, v j * coeff (bits (s.erase j)) P := by
  rw [lin_coeff]
  symm
  apply Eq.trans _ (Finset.sum_subset (subset_univ s) (f := fun j => v j *
    (if bits s j = 0 then 0 else coeff (bits s - Finsupp.single j 1) P)) (by
    intro j _ hj
    simp [bits_at, hj]))
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [bits_erase hj]
  simp [bits_at, hj]

/-- Product of the indicated powers of the linear row forms. -/
def rows (B : I → J → K) (e : I →₀ ℕ) : MvPolynomial J K :=
  ∏ i, lin (B i) ^ e i

omit [DecidableEq J] [DecidableEq I] in
lemma rows_add (B : I → J → K) (e : I →₀ ℕ) (i : I) :
    rows B (e + Finsupp.single i 1) = lin (B i) * rows B e := by
  classical
  simp only [rows, Finsupp.add_apply, pow_add, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_apply, hji, Ne.symm hji]
  · simp

omit [DecidableEq J] [DecidableEq I] in
lemma rows_zero (B : I → J → K) : rows B 0 = 1 := by simp [rows]

omit [DecidableEq I] [Fintype I] in
theorem insert_coeff (B : I → J → K) (i : I) (s : Finset J) (x : J)
    (hx : x ∉ s) (P : MvPolynomial J K) :
    coeff (bits (insert x s)) (lin (B i) * P) =
      B i x * coeff (bits s) P +
      ∑ j ∈ s, B i j * coeff (bits (insert x (s.erase j))) P := by
  rw [select, sum_insert hx, erase_insert hx]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hne : j ≠ x := by rintro rfl; exact hx hj
  rw [erase_insert_of_ne hne.symm]

omit [DecidableEq J] in
lemma expo_lower (B : I → J → K) (e : I →₀ ℕ) (i j : I) (h : e j ≠ 0) :
    rows B (e + Finsupp.single i 1 - Finsupp.single j 1) =
    lin (B i) * rows B (e - Finsupp.single j 1) := by
  rw [← rows_add]
  congr 1
  ext k
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h3
  all_goals subst_vars; omega

/-- Extracting a single power of x from a product of powers. -/
theorem row_rec (B : I → J → K) (e : I →₀ ℕ) (x : J) (s : Finset J) (hx : x ∉ s) :
    coeff (bits (insert x s)) (rows B e) =
    ∑ i, (e i : K) * B i x * coeff (bits s) (rows B (e - Finsupp.single i 1)) := by
  have step : ∀ (m : I →₀ ℕ) (i : I),
      (∀ t : Finset J, x ∉ t → coeff (bits (insert x t)) (rows B m) =
        ∑ a, (m a : K) * B a x * coeff (bits t) (rows B (m - Finsupp.single a 1))) →
      ∀ t : Finset J, x ∉ t → coeff (bits (insert x t)) (rows B (m + Finsupp.single i 1)) =
        ∑ a, (((m + Finsupp.single i 1 : I →₀ ℕ) a) : K) * B a x *
         coeff (bits t) (rows B (m + Finsupp.single i 1 - Finsupp.single a 1)) := by
    intro m i ih t ht
    rw [rows_add, insert_coeff _ _ _ _ ht]
    simp only [Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · conv_lhs =>
        arg 2; ext j
        rw [ih _ (fun h => ht (mem_of_mem_erase h)), Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : m a = 0
      · simp [ha]
      rw [expo_lower B m i a ha, select, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    · rw [Finset.sum_eq_single i]
      · simp
      · intro a _ h
        simp [Finsupp.single_apply, h, Ne.symm h]
      · simp
  induction e using Finsupp.induction generalizing s with
  | zero =>
    have nz : (0 : J →₀ ℕ) ≠ bits (insert x s) := by
      intro h
      have h' := DFunLike.congr_fun h x
      simp [bits_at] at h'
    simp [rows_zero, coeff_one, nz]
  | @single_add i k f _ _ ih =>
    clear * - B x step ih hx
    rw [add_comm]
    induction k generalizing s with
    | zero => simpa using ih s hx
    | succ k h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ i h s hx

def fact (e : I →₀ ℕ) : K := ∏ i, (Nat.factorial (e i) : K)

omit [DecidableEq I] in
lemma fact_zero : fact (0 : I →₀ ℕ) (K := K) = 1 := by simp [fact]

lemma fact_step (e : I →₀ ℕ) (i : I) (hi : e i ≠ 0) :
    (e i : K) * fact (e - Finsupp.single i 1) = fact e := by
  rw [fact, fact, ← Finset.mul_prod_erase _ _ (mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (Nat.factorial (e j) : K)) (mem_univ i), ← mul_assoc]
  congr 1
  · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have h : e i = (e i - 1) + 1 := by omega
    rw [← Nat.cast_mul]
    exact congrArg (Nat.cast : ℕ → K) (show e i * Nat.factorial (e i - 1) = Nat.factorial (e i) from by
      conv_rhs => rw [h, Nat.factorial_succ]
      rw [← h])
  · apply Finset.prod_congr rfl
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    simp [Finsupp.single_apply, h, Ne.symm h]

/-- Each column has its own variable even for repeated columns. -/
theorem transpose (B : I → J → K) (s : Finset J) (e : I →₀ ℕ) :
    coeff (bits s) (rows B e) =
      fact e * coeff e (∏ j ∈ s, lin (fun i => B i j)) := by
  induction s using Finset.induction_on generalizing e with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    by_cases h : e = 0
    · subst e; simp [bits, rows_zero, fact_zero]
    rw [if_neg (Ne.symm h), mul_zero]
    have ex : ∃ i, e i ≠ 0 := by
      by_contra! no
      exact h (Finsupp.ext no)
    obtain ⟨i,hi⟩ := ex
    have le : Finsupp.single i 1 ≤ e := Finsupp.single_le_iff.mpr (by omega)
    have hr := rows_add B (e - Finsupp.single i 1) i
    rw [tsub_add_cancel_of_le le] at hr
    rw [hr, select, Finset.sum_empty]
  | @insert x s hx ih =>
    rw [row_rec B e x s hx, prod_insert hx, lin_coeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : e i = 0
    · simp [hi]
    rw [if_neg hi, ih, ← fact_step (K := K) e i hi]
    ring

#print axioms transpose
end AJT.WangYang
end
