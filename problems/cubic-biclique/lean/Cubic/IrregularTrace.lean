import Cubic.IrregularLaws

/-! The triangle coefficient is the trace of three second-moment matrices. -/
noncomputable section
namespace Cubic.Irregular
open Finset Matrix Rate

variable {S I : Type*} [Fintype S] [Fintype I]

noncomputable def dots (X : S → I → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => ∑ a, X i a * X j a

noncomputable def secondMoment (X : S → I → ℝ) (m : S → ℝ) : Matrix I I ℝ :=
  Matrix.of fun a b => ∑ i, m i * X i a * X i b

omit [Fintype S] in
theorem dots_sym (X : S → I → ℝ) (i j : S) : dots X i j = dots X j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem dots_psd (X : S → I → ℝ) (f : S → ℝ) :
    0 ≤ ∑ i, f i * ∑ j, dots X i j * f j := by
  calc
    0 ≤ ∑ a, (∑ i, f i * X i a) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    _ = _ := by
      simp only [dots,of_apply,pow_two,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem sums_commute (F : S → S → S → I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, F i j k a b c) =
    ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, F i j k a b c := by
  let g (x : S × S × S) (y : I × I × I) := F x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2
  have h : (∑ x, ∑ y, g x y) = ∑ y, ∑ x, g x y := sum_comm
  simpa only [g,Fintype.sum_prod_type] using h

private theorem expand_three (f g h : S → ℝ) :
    (∑ i, f i) * (∑ j, g j) * (∑ k, h k) = ∑ i, ∑ j, ∑ k, f i * g j * h k := by
  simp only [← mul_sum,← sum_mul]

theorem mixed_trace (X : S → I → ℝ) (m n l : S → ℝ) :
    triangleTerm (dots X) m n l = trace (secondMoment X m * secondMoment X n * secondMoment X l) := by
  simp only [trace,diag_apply,mul_apply]
  conv_rhs =>
    enter [2,r,2,s]
    rw [sum_mul]
  simp only [triangleTerm,av,dots,of_apply,secondMoment,expand_three]
  simp only [mul_sum]
  rw [sums_commute]
  -- LHS indices follow the three edges ij, jk and ik. The trace
  -- expands in the order ik, jk, ij.
  rw [sum_comm]
  conv_lhs =>
    enter [2,b]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem trace_nonnegative (X : S → I → ℝ) {m n l : S → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hl : ∀ i, 0 ≤ l i)
    (he : m = n ∨ n = l ∨ l = m) :
    0 ≤ trace (secondMoment X m * secondMoment X n * secondMoment X l) := by
  rw [← mixed_trace]
  exact coincident (dots_sym X) (dots_psd X) hm hn hl he

end Cubic.Irregular
