import Generic.Section
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A quantitative certificate for a surjective system with a positive solution

The proposed right inverse and null vector need only have small residuals.
All numerical inequalities are checked after clearing denominators.
-/

namespace AJT.Weights.Path
open Finset
noncomputable section
variable {A R S : Type} [Fintype A] [Fintype R] [DecidableEq R] [Nonempty R]

def pairing (x y : A → ℝ) := ∑ a, x a * y a

def adjust (N : R → A → ℝ) (x : R → ℝ) (a : A) := ∑ j, N j a * x j

omit [DecidableEq R] [Nonempty R] in
lemma adjust_dot (y : A → ℝ) (N : R → A → ℝ) (x : R → ℝ) :
    pairing y (adjust N x) = ∑ j, pairing y (N j) * x j := by
  simp only [pairing,adjust,mul_sum,sum_mul, mul_assoc]
  rw [sum_comm]

def tested (M : R → A → ℝ) (N : R → A → ℝ) : (R → ℝ) →ₗ[ℝ] (R → ℝ) where
  toFun x i := ∑ j, pairing (M i) (N j) * x j
  map_add' := by intros; ext; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro t x
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact Fintype.sum_congr _ _ (fun _ => mul_left_comm _ _ _)

omit [DecidableEq R] [Nonempty R] in
lemma product_bound {x y : R → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hx : ∀ j, |x j| ≤ a) (hy : ∀ j, |y j| ≤ b) :
    |∑ j, x j * y j| ≤ Fintype.card R * (a*b) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h : (∑ j, |x j * y j|) ≤ ∑ _j : R, a*b := by
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul (hx j) (hy j) (abs_nonneg _) ha
  simpa using h

variable (M N : R → A → ℝ) {s e : ℝ}
  (se : 2 * Fintype.card R * e < s) (ne : 0 ≤ e)
  (approx : ∀ i j, |pairing (M i) (N j) - (if i = j then s else 0)| ≤ e)

include se ne approx in
omit [Nonempty R] in
theorem max_control (x : R → ℝ) (k : R) (maximal : ∀ j, |x j| ≤ |x k|) :
    s * |x k| ≤ 2 * |tested M N x k| := by
  have err := product_bound (x := fun j => pairing (M k) (N j) - if k = j then s else 0)
    ne (approx k) maximal
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq] at err
  change |tested M N x k - s * x k| ≤ _ at err
  have pos : 0 < s := lt_of_le_of_lt (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) ne) se
  have h := abs_sub (tested M N x k) (tested M N x k - s * x k)
  rw [sub_sub_cancel,abs_mul,abs_of_pos pos] at h
  linarith [mul_le_mul_of_nonneg_right se.le (abs_nonneg (x k))]

include se ne approx in
lemma onto : Function.Surjective (tested M N) := by
  apply LinearMap.injective_iff_surjective.mp
  intro x y h
  obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset R) (fun j => |(x-y) j|) univ_nonempty
  have b := max_control M N se ne approx (x-y) k (fun j => hk j (mem_univ _))
  rw [map_sub,h,sub_self,Pi.zero_apply,abs_zero,mul_zero] at b
  have hs : 0 < s := lt_of_le_of_lt (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) ne) se
  have z : |(x-y) k| ≤ 0 := nonpos_of_mul_nonpos_right b hs
  apply sub_eq_zero.mp
  ext j
  exact abs_nonpos_iff.mp ((hk j (mem_univ _)).trans z)

include se ne approx in
theorem certified (w : A → ℝ) (test : S → A → ℝ) (hw : ∀ i, |pairing (M i) w| ≤ e)
    {u v : ℝ} (nv : 0 ≤ v) (budget : Fintype.card R * (v * (2*e)) ≤ s * u)
    (good : ∀ j, u < pairing (test j) w) (control : ∀ j i, |pairing (test j) (N i)| ≤ v) :
    FullRows M ∧ ∃ z : A → ℝ, (∀ i, pairing (M i) z = 0) ∧ ∀ j, 0 < pairing (test j) z := by
  have surj := onto M N se ne approx
  constructor
  · intro y
    obtain ⟨x,eq⟩ := surj y
    refine ⟨adjust N x, fun i => ?_⟩
    exact (adjust_dot _ _ _).trans (congrFun eq i)
  obtain ⟨x,eq⟩ := surj (fun i => pairing (M i) w)
  obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset R) (fun j => |x j|) univ_nonempty
  have b := max_control M N se ne approx x k (fun j => hk j (mem_univ _))
  rw [eq] at b
  have low : s * |x k| ≤ 2*e := b.trans (mul_le_mul_of_nonneg_left (hw k) zero_le_two)
  have sub (y : A → ℝ) :
      pairing y (w - adjust N x) = pairing y w - ∑ j, pairing y (N j) * x j := by
    rw [← adjust_dot]
    simp only [pairing, Pi.sub_apply, mul_sub, sum_sub_distrib]
  refine ⟨w-adjust N x, fun i => ?_, fun j => ?_⟩
  · rw [sub]
    exact sub_eq_zero.mpr (congrFun eq i).symm
  rw [sub]
  apply sub_pos.mpr
  apply lt_of_le_of_lt _ (good j)
  apply (le_abs_self _).trans
  apply (product_bound nv (control j) (fun i => hk i (mem_univ _))).trans
  have hs : 0 < s := lt_of_le_of_lt (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) ne) se
  apply (mul_le_mul_left hs).mp
  rw [mul_left_comm s, mul_left_comm s]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low nv)
    (Nat.cast_nonneg _)).trans budget

#print axioms certified
end
end AJT.Weights.Path
