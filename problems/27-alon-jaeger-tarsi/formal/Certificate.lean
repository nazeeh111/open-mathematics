import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Matrix.Mul

/-!
# A top coefficient yields an actual matrix witness

For each row and each coordinate, positive multiplicities are allowed.
The coefficient hypothesis is exactly a nonzero top coefficient below
the grid sizes. No invertibility or characteristic assumption is needed
for this implication.
-/

namespace AJT
namespace Coefficient
open MvPolynomial
noncomputable section

variable {ι K : Type*} [Field K]

/-- Agreement at the specified degree, with no terms of higher degree. -/
private structure SameTop (d : ℕ) (P Q : MvPolynomial ι K) : Prop where
  left : P.totalDegree ≤ d
  right : Q.totalDegree ≤ d
  coeff_eq : ∀ a : ι →₀ ℕ, a.degree = d → coeff a P = coeff a Q

private lemma coeff_vanish {P : MvPolynomial ι K} {a : ι →₀ ℕ}
    (h : P.totalDegree < a.degree) : coeff a P = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  exact h

private lemma SameTop.mul {d d' : ℕ} {P Q P' Q' : MvPolynomial ι K}
    (h : SameTop d P Q) (h' : SameTop d' P' Q') :
    SameTop (d+d') (P * P') (Q * Q') := by
  classical
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.left h'.left),
    (totalDegree_mul _ _).trans (Nat.add_le_add h.right h'.right), ?_⟩
  intro a ha
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨b, c⟩ hbc
  simp only [Finset.mem_antidiagonal] at hbc
  rw [← hbc, Finsupp.degree_add] at ha
  change coeff b P * coeff c P' = coeff b Q * coeff c Q'
  by_cases hb : d < b.degree
  · rw [coeff_vanish (lt_of_le_of_lt h.left hb),
        coeff_vanish (lt_of_le_of_lt h.right hb), zero_mul, zero_mul]
  by_cases hc : d' < c.degree
  · rw [coeff_vanish (lt_of_le_of_lt h'.left hc),
        coeff_vanish (lt_of_le_of_lt h'.right hc), mul_zero, mul_zero]
  rw [h.coeff_eq b (by omega), h'.coeff_eq c (by omega)]

private lemma SameTop.one : SameTop 0 (1 : MvPolynomial ι K) 1 :=
  ⟨le_of_eq totalDegree_one, le_of_eq totalDegree_one, fun _ _ => rfl⟩

private lemma SameTop.pow {P Q : MvPolynomial ι K} (h : SameTop 1 P Q) (n : ℕ) :
    SameTop n (P^n) (Q^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (SameTop.one (ι := ι) (K := K))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

private lemma SameTop.prod {τ : Type*} {d : τ → ℕ} {P Q : τ → MvPolynomial ι K}
    (h : ∀ i, SameTop (d i) (P i) (Q i)) (S : Finset τ) :
    SameTop (∑ i ∈ S, d i) (∏ i ∈ S, P i) (∏ i ∈ S, Q i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty]
    exact SameTop.one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a).mul ih

private lemma SameTop.shift (P : MvPolynomial ι K) (a : K) (h : P.totalDegree ≤ 1) :
    SameTop 1 P (P - (C a : MvPolynomial ι K)) := by
  refine ⟨h, (totalDegree_sub _ _).trans (max_le h (by simp)), ?_⟩
  intro t ht
  have hh : (C a : MvPolynomial ι K).totalDegree < t.degree := by
    rw [ht, totalDegree_C]
    exact Nat.zero_lt_one
  rw [coeff_sub, coeff_vanish hh, sub_zero]

variable [Fintype ι]

/-- The linear form for row i, with variables indexed by the columns. -/
def rowForm (A : Matrix ι ι K) (i : ι) : MvPolynomial ι K :=
  ∑ j, C (A i j) * X j

theorem eval_rowForm (A : Matrix ι ι K) (x : ι → K) (i : ι) :
    eval x (rowForm A i) = A.mulVec x i := by
  simp [rowForm, Matrix.mulVec, dotProduct]

private lemma row_bound (A : Matrix ι ι K) (i : ι) :
    (rowForm A i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

/-- A product of the input coordinates and the output coordinates. -/
def product (A : Matrix ι ι K) (a b : ι → ℕ) : MvPolynomial ι K :=
  ∏ i, (X i)^a i * (rowForm A i)^b i

/-- Transfer of a coefficient certificate to avoidance on a specified grid. -/
theorem affine_of_coeff (A : Matrix ι ι K) (a b : ι → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (t : ι →₀ ℕ) (hd : t.degree = ∑ i, (a i + b i))
    (hn : coeff t (product A a b) ≠ 0) (grid : ι → Finset K)
    (hs : ∀ i, t i < (grid i).card) (α β : ι → K) :
    ∃ x : ι → K, (∀ i, x i ∈ grid i) ∧
      (∀ i, x i ≠ α i) ∧ (∀ i, A.mulVec x i ≠ β i) := by
  classical
  let P : MvPolynomial ι K :=
    ∏ i, (X i - (C (α i) : MvPolynomial ι K))^a i * (rowForm A i - (C (β i) : MvPolynomial ι K))^b i
  have htop : SameTop (∑ i, (a i + b i)) (product A a b) P := by
    apply SameTop.prod
    intro i
    exact ((SameTop.shift (X i) (α i) (by simp)).pow (a i)).mul
      ((SameTop.shift (rowForm A i) (β i) (row_bound A i)).pow (b i))
  have hP : coeff t P ≠ 0 := (htop.coeff_eq t hd) ▸ hn
  have heq : P.totalDegree = t.degree := by
    apply Nat.le_antisymm (htop.right.trans hd.ge)
    exact le_of_not_gt (fun h => hP (coeff_vanish h))
  obtain ⟨x, hx, h⟩ :=
    combinatorial_nullstellensatz_exists_eval_nonzero P t hP heq grid hs
  have hval : ∀ i, (x i - α i)^a i * (A.mulVec x i - β i)^b i ≠ 0 := by
    intro i
    dsimp only [P] at h
    rw [map_prod] at h
    simpa only [map_mul, map_pow, map_sub, eval_X, eval_C, eval_rowForm] using
      (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))
  refine ⟨x, hx, ?_, ?_⟩
  · intro i eq
    apply hval i
    rw [eq, sub_self, zero_pow (ha i).ne', zero_mul]
  · intro i eq
    apply hval i
    rw [eq, sub_self, zero_pow (hb i).ne', mul_zero]

/-- Homogeneous specialization over any finite field. -/
theorem nowhere_zero_of_coeff [Fintype K] (A : Matrix ι ι K) (a b : ι → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (t : ι →₀ ℕ) (hd : t.degree = ∑ i, (a i + b i))
    (hn : coeff t (product A a b) ≠ 0) (hs : ∀ i, t i < Fintype.card K) :
    ∃ x : ι → K, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) := by
  classical
  obtain ⟨x, _, h⟩ := affine_of_coeff A a b ha hb t hd hn (fun _ => Finset.univ)
    (by simpa only [Finset.card_univ] using hs) (fun _ => 0) (fun _ => 0)
  exact ⟨x, h⟩

/-- The exponent vector with one copy of each variable and a second
copy at the positions of J. -/
def doubled (J : Finset ι) : ι →₀ ℕ := by
  classical
  exact Finsupp.equivFunOnFinite.symm (fun i => 1 + if i ∈ J then 1 else 0)

lemma doubled_pos (J : Finset ι) (i : ι) : 0 < doubled J i := by
  classical
  change 0 < 1 + if i ∈ J then 1 else 0
  omega

lemma doubled_degree (J : Finset ι) :
    (doubled J).degree = Fintype.card ι + J.card := by
  classical
  have h : (doubled J).support = Finset.univ := by
    ext i
    simp only [Finsupp.mem_support_iff, ne_eq, Finset.mem_univ, iff_true]
    exact (doubled_pos J i).ne'
  rw [Finsupp.degree, h]
  change (∑ i, (1 + if i ∈ J then 1 else 0 : ℕ)) = _
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp

/-- The coefficient in (1.1) of the cyclic flats paper suffices for
affine avoidance. Only the coefficient and the equal cardinalities
are needed for this direction. -/
theorem affine_of_doubled [Fintype K] (hq : 4 ≤ Fintype.card K)
    (A : Matrix ι ι K) (S J : Finset ι) (hc : S.card = J.card)
    (hn : coeff (doubled J) (∏ i, (rowForm A i)^(doubled S i)) ≠ 0)
    (α β : ι → K) :
    ∃ x : ι → K, (∀ i, x i ≠ α i) ∧ (∀ i, A.mulVec x i ≠ β i) := by
  classical
  let e := doubled (∅ : Finset ι)
  have he (i : ι) : 0 < e i := doubled_pos ∅ i
  have hs : e.support = Finset.univ := by
    ext i
    simp only [Finsupp.mem_support_iff, ne_eq, Finset.mem_univ, iff_true]
    exact (he i).ne'
  have ht : (doubled S).support = Finset.univ := by
    ext i
    simp only [Finsupp.mem_support_iff, ne_eq, Finset.mem_univ, iff_true]
    exact (doubled_pos S i).ne'
  have hd : (e + doubled J).degree = ∑ i, (e i + doubled S i) := by
    rw [Finsupp.degree_add, doubled_degree J, ← hc, ← doubled_degree S,
        Finset.sum_add_distrib, Finsupp.degree, Finsupp.degree, hs, ht]
  have hnew : coeff (e + doubled J) (product A e (doubled S)) ≠ 0 := by
    have hm : (∏ i, X i ^ e i : MvPolynomial ι K) = monomial e 1 := by
      simpa only [hs] using (prod_X_pow_eq_monomial (s := e) (R := K))
    rw [product, Finset.prod_mul_distrib, hm, coeff_monomial_mul, one_mul]
    exact hn
  have hb (i : ι) : (e + doubled J) i < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    change (1 + if i ∈ (∅ : Finset ι) then 1 else 0) + (1 + if i ∈ J then 1 else 0) < _
    by_cases hx : i ∈ J <;> simp [hx] <;> omega
  obtain ⟨x, _, hx⟩ := affine_of_coeff A e (doubled S) he (doubled_pos S)
    (e + doubled J) hd hnew (fun _ => Finset.univ) hb α β
  exact ⟨x, hx⟩

#print axioms affine_of_doubled

#print axioms affine_of_coeff
#print axioms nowhere_zero_of_coeff

end
end Coefficient
end AJT
