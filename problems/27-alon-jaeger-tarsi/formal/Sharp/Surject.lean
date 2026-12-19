import Generic.LocalPaths

/-!
# Surjectivity of the moment equations

First test a matrix against its transpose. Injectivity of the transpose
gives an invertible square Gram matrix. For translated moments, two
offsets at each letter separate the two rows, and the remaining
equations reduce to ordinary polynomial interpolation.
-/
namespace AJT.Weights.Path.Sector
open Finset Polynomial
noncomputable section

lemma gram_surjective {A R : Type} [Fintype A] [Fintype R] (M : R → A → ℝ)
    (inj : ∀ x : R → ℝ, (∀ a, ∑ i, M i a * x i = 0) → ∀ i, x i = 0) :
    FullRows M := by
  classical
  have check (x : R → ℝ) (e : tested M M x = 0) : x = 0 := by
    have s : ∑ a, (adjust M x a)^2 = 0 := by
      calc
        _ = ∑ i, pairing (M i) (adjust M x) * x i := by
          simp only [pairing,sum_mul]
          rw [sum_comm (s:=univ) (t:=univ) (f:=fun i a => M i a * adjust M x a * x i)]
          apply Fintype.sum_congr
          intro a
          rw [pow_two]
          conv_lhs => rhs; unfold adjust
          rw [mul_sum]
          apply Fintype.sum_congr
          intro i
          ring
        _ = 0 := by
          apply sum_eq_zero
          intro i _
          rw [adjust_dot,show (∑ j, pairing (M i) (M j) * x j) = 0 from congrFun e i,zero_mul]
    funext i
    exact inj x (fun a => sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ univ) => sq_nonneg (adjust M x a))).mp s a
        (mem_univ _))) i
  have good : Function.Injective (tested M M) := by
    intro x y eq
    exact sub_eq_zero.mp (check _ (by rw [map_sub,eq,sub_self]))
  intro w
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp good w
  exact ⟨adjust M x, fun i => (adjust_dot _ _ _).trans (congrFun hx i)⟩

variable {p h : ℕ} [Fact p.Prime] {z : ℝ}

abbrev R (p : ℕ) := Fin (p-2) × Bool

def offset (i : Bool) : ZMod p := if i then 1 else 0

def moments (z : ℝ) (b : ZMod p) (t : ZMod p → ℝ)
    (i : R p) (a : ZMod p × ZMod p) :=
  t a.1 ^ i.1.val * wave z (a.1*b+a.2+offset i.2)

def poly {n : ℕ} (u : Fin n → ℝ) : ℝ[X] :=
  ∑ i, Polynomial.C (u i) * X^i.val

lemma eval_poly {n : ℕ} (u : Fin n → ℝ) (x : ℝ) :
    (poly u).eval x = ∑ i, x^i.val * u i := by
  simp only [poly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  exact Fintype.sum_congr _ _ (fun i => mul_comm _ _)

lemma poly_degree {n : ℕ} (u : Fin n → ℝ) (pos : 0<n) :
    (poly u).natDegree < n := by
  apply lt_of_le_of_lt _ (show n-1<n by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow,zero_add]
  omega

lemma poly_zero {n : ℕ} (u : Fin n → ℝ) (e : poly u = 0) (i : Fin n) : u i = 0 := by
  have q := congrArg (fun f : ℝ[X] => f.coeff i.val) e
  simpa [poly,finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using q

lemma distinct_full (odd : p = 2*h+1)
    (nz : wave z (1 : ZMod p) ^ 2 ≠ 1)
    (b : ZMod p) (t : ZMod p → ℝ) (inj : Function.Injective t) :
    FullRows (moments z b t) := by
  have pos := (Fact.out : p.Prime).two_le
  apply gram_surjective
  intro x ht
  let F (d : Bool) := poly (fun i => x (i,d))
  have q (a c : ZMod p) : (F false).eval (t a) * wave z c +
        (F true).eval (t a) * wave z (c+1) = 0 := by
    have m := ht (a,c-a*b)
    rw [Fintype.sum_prod_type] at m
    simp only [F,eval_poly,sum_mul,← sum_add_distrib]
    rw [← m]
    apply Fintype.sum_congr
    intro i
    simp only [Fintype.sum_bool,moments,offset,Bool.false_eq_true,if_false,if_true,
      add_sub_cancel,add_zero]
    ring
  have val (d : Bool) (a : ZMod p) : (F d).eval (t a) = 0 := by
    have e := q a 0
    have v := q a (-1)
    rw [wave_zero,zero_add,mul_one] at e
    rw [wave_even,neg_add_cancel,wave_zero,mul_one] at v
    have k : (F true).eval (t a) * (wave z (1 : ZMod p) ^ 2 - 1) = 0 := by
      linear_combination wave z (1 : ZMod p) * e - v
    have y := (mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr nz)
    cases d
    · rw [y,zero_mul,add_zero] at e
      exact e
    exact y
  have z0 (d : Bool) : F d = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
    · exact val d
    rw [ZMod.card]
    exact (poly_degree _ (by omega : 0<p-2)).trans_le (Nat.sub_le _ _)
  rintro ⟨i,d⟩
  exact poly_zero _ (z0 d) i

#print axioms distinct_full
end
end AJT.Weights.Path.Sector
