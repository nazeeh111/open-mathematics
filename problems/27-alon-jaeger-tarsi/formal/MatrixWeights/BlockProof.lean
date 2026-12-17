import MatrixWeights.Blocks

/-!
# Exact matrix identities from the scalar rows printed in the certificates
-/
namespace AJT.Weights
open Finset
variable {p s m d h : ℕ}

lemma Geometry.dual (G : Geometry p s m d) {v : Slots s m → Fin d → ℤ} {k : ℤ}
    (test : G.dualTest v k = true) :
    ∀ i j, (∑ a, ((v a i : ℝ) / k) * G.dir a j) = if i = j then 1 else 0 := by
  simp only [dualTest,Bool.and_eq_true,bne_iff_ne,allF_iff,beq_iff_eq,sumF_eq] at test
  intro i j
  have nz : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr test.1
  have H : (∑ a, v a i * G.dir a j) = if i = j then k else 0 := by
    simp only [Fintype.sum_sum_type, dir, Sum.elim_inl, Sum.elim_inr]
    exact test.2 i j
  have hc := congrArg (fun x : ℤ => (x : ℝ)) H
  by_cases ij : i = j
  · rw [if_pos ij] at hc ⊢
    push_cast at hc
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
    rw [← sum_mul,hc,mul_inv_cancel₀ nz]
  · rw [if_neg ij] at hc ⊢
    push_cast at hc
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
    rw [← sum_mul,hc,zero_mul]

lemma Geometry.coeff_symm (G : Geometry p s m d) (i j : Fin d) :
    G.coeff i j = G.coeff j i := by
  funext a
  rcases a with a|a|a|a <;> simp [coeff, mul_comm,add_comm]

namespace Scalars
variable [NeZero p] (G : Geometry p s m d) (b : ZMod p) (r : Scalars p s m)

theorem zero_of_test (test : zeroTest G b r = true) (i j : Fin d) (k : ZMod p) :
    ∑ a, G.coeff i j a * r.rows a (k - G.letters a * b) = 0 := by
  have t (i j : Fin d) (le : j ≤ i) :
      ∑ a, G.coeff i j a * r.rows a (k - G.letters a * b) = 0 := by
    have q := allF_iff.mp (allF_iff.mp test i) j
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr le,false_or,zeroAt,
      allZ_iff,beq_iff_eq,sumF_eq] at q
    simp only [Fintype.sum_sum_type, rows, Geometry.coeff, Geometry.letters,
      Sum.elim_inl, Sum.elim_inr]
    exact q k
  rcases le_total j i with l|l
  · exact t i j l
  rw [G.coeff_symm i j]
  exact t j i l

variable (z : ℝ) (odd : p = 2*h+1) (eq : C z (h+1) = C z h)
variable {c e : ℕ → ℤ}

theorem even_of_pos (test : pos c e r = true) (a : Vars s m) (k : ZMod p) :
    r.rows a (-k) = r.rows a k := by
  simp only [pos,symmetric, Bool.and_eq_true,allF_iff,allZ_iff,beq_iff_eq] at test
  rcases a with a|a|a|a
  · exact (test.1 a).2 k
  · exact (test.2 a).1.1.1.1.1 k
  · exact (test.2 a).1.1.1.1.2 k
  · exact (test.2 a).1.1.1.2 k

private lemma scale_pos {q : ℤ} (hq : 0 < q) (r : ZMod p → ℤ)
    (hp : 0 < lower c e r) (hb : (lower c e r : ℝ) ≤ (2*q)*realEval z r) :
    0 < realEval z r := by
  have a : (0 : ℝ) < lower c e r := Int.cast_pos.mpr hp
  have b : (0 : ℝ) < q := Int.cast_pos.mpr hq
  exact pos_of_mul_pos_right (a.trans_le hb) (mul_pos zero_lt_two b).le

private lemma det_pos {x y t : ℝ} {a b u l : ℤ} {q : ℝ} (hq : 0 < q)
    (hx : (a : ℝ) ≤ q*x) (hy : (b : ℝ) ≤ q*y) (ht : (l : ℝ) ≤ q*t ∧ q*t ≤ u)
    (ha : 0 < a) (hb : 0 < b) (hd : max |l| |u| * max |l| |u| < a*b) :
    t*t < x*y := by
  have a0 : (0 : ℝ) < a := Int.cast_pos.mpr ha
  have b0 : (0 : ℝ) < b := Int.cast_pos.mpr hb
  have lt := (Int.cast_lt (R := ℝ)).mpr hd
  push_cast at lt
  have bound : |q*t| ≤ max |(l : ℝ)| |(u : ℝ)| := by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le.mp ((neg_le_abs _).trans (le_max_left _ _))) ht.1
    exact ht.2.trans ((le_abs_self _).trans (le_max_right _ _))
  have tt := mul_self_le_mul_self (abs_nonneg _) bound
  rw [abs_mul_abs_self] at tt
  have res := (tt.trans_lt lt).trans_le (mul_le_mul hx hy b0.le (a0.le.trans hx))
  rw [mul_mul_mul_comm q t q t,mul_mul_mul_comm q x q y] at res
  exact lt_of_mul_lt_mul_left res (mul_pos hq hq).le

include odd in
theorem valid {q : ℤ} (hq : 0 < q)
    (approx : ∀ n, n ≤ h → |(q : ℝ)*C z n - c n| ≤ e n)
    (test : pos c e r = true) :
    (∀ a, 0 < realEval z (r.line a)) ∧
      ∀ a, 0 < realEval z (r.x a) ∧
        realEval z (r.t a)*realEval z (r.t a) < realEval z (r.x a)*realEval z (r.y a) := by
  have hb (a : ZMod p → ℤ) := eval_bounds z odd c e q a approx
  simp only [pos,Bool.and_eq_true,allF_iff,decide_eq_true_eq] at test
  constructor
  · intro i
    exact scale_pos z hq _ (test.1 i).1 (hb _).1
  intro i
  have a := test.2 i
  have qp : (0 : ℝ) < q := Int.cast_pos.mpr hq
  exact ⟨scale_pos z hq _ a.1.1.2 (hb _).1,
    det_pos (mul_pos zero_lt_two qp) (hb _).1 (hb _).1 (hb _) a.1.1.2 a.1.2 a.2⟩

include odd eq in
lemma expanded (hp : pos c e r = true) (ht : zeroTest G b r = true)
    (i j : Fin d) (t : ZMod p) :
    (∑ a, realEval z (r.line a) * (G.v a i : ℝ) * G.v a j *
      wave z (G.singles a*b+t)) +
    ((∑ a, realEval z (r.x a) * (G.f a i : ℝ) * G.f a j * wave z (G.planes a*b+t)) +
    ((∑ a, realEval z (r.y a) * (G.g a i : ℝ) * G.g a j * wave z (G.planes a*b+t)) +
     (∑ a, realEval z (r.t a) * ((G.f a i : ℝ)*G.g a j + G.f a j*(G.g a i : ℝ)) *
       wave z (G.planes a*b+t)))) = 0 := by
  have a := convolution z odd eq (fun a => G.letters a*b) (G.coeff i j)
    r.rows (even_of_pos r hp) (zero_of_test G b r ht i j) t
  simp only [Fintype.sum_sum_type, rows, Geometry.coeff, Geometry.letters, Sum.elim_inl,
    Sum.elim_inr, Int.cast_add, Int.cast_mul, ← mul_assoc] at a
  exact a

end Scalars
end AJT.Weights
