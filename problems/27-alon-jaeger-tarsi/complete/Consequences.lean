import GridTransfer
import DualDensity
import ListTheorem
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Affine avoidance, interpolation and counting at five

Apply the surplus-one list theorem to the coordinate forms, the rows of
an invertible matrix and one arbitrary nonzero row. No choice of certificate
or nonzero coefficient remains in the matrix statements.
-/

noncomputable section
namespace AJT.Graded
open MvPolynomial Finset
open scoped Classical
attribute [local instance] WangYang.primeFive

variable {I R : Type} [Fintype I] [Fintype R]

/-- Any list of nonzero forms satisfying the surplus-one bound avoids
arbitrary individual offsets. -/
theorem list_avoid (M : R → I → ZMod 5) (hn : ∀ r, M r ≠ 0)
    (hd : DualCount.SurplusLE (ZMod 5) M 1) (b : R → ZMod 5) :
    ∃ x : I → ZMod 5, ∀ r, ∑ i, M r i * x i ≠ b r := by
  have hl (r : R) : (WangYang.lin (M r)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
  have ht := GridTransfer.TopPart.prod (fun r => WangYang.lin (M r)) hl b univ
  obtain ⟨x,hx⟩ := ht.nonzero (by rw [ZMod.card]; exact listTheorem M hn hd)
  rw [map_prod] at hx
  refine ⟨x, fun r => ?_⟩
  simpa only [WangYang.lin, map_sub, map_sum, map_mul, eval_C, eval_X, sub_ne_zero]
    using prod_ne_zero_iff.mp hx r (mem_univ r)

variable [DecidableEq I]

private theorem primal_grid (B : R → I → ZMod 5) (hn : ∀ r, B r ≠ 0)
    (hd : DualCount.SurplusLE (ZMod 5) (DualCount.primal B) 1) :
    ¬ WangYang.Killed 5 ((∏ i, X i) * ∏ r, WangYang.lin (B r)) := by
  have hp : ∀ x, DualCount.primal B x ≠ 0 := by
    rintro (i | r)
    · intro he
      have hi := congrFun he i
      simp [DualCount.primal] at hi
    · exact hn r
  have coord (i : I) : WangYang.lin (Pi.single i (1 : ZMod 5)) = X i := by
    simp [WangYang.lin, Pi.single_apply, ite_mul]
  have h := listTheorem (DualCount.primal B) hp hd
  rw [Fintype.prod_sum_type] at h
  simpa only [DualCount.primal, Sum.elim_inl, Sum.elim_inr, coord] using h

/-- The two bases survive even in dimension zero. -/
theorem matrix_survives (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det) :
    ¬ WangYang.Killed 5 ((∏ i, X i) * ∏ i, WangYang.lin (A i)) := by
  have hu := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  apply primal_grid A (fun i => (Matrix.linearIndependent_rows_of_isUnit hu).ne_zero i)
  apply (DualCount.graph_surplus_iff A 1).mpr
  intro U
  exact (DualCount.graph_bounds A hu U).1.trans (Nat.le_add_right _ _)

/-- Multiplication by the two basis products is injective in degree one. -/
theorem matrix_survives_extra (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det) :
    GridTransfer.survives_extra A := by
  have hu := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  intro v hv
  have hn : ∀ r, DualCount.extra A v r ≠ 0 := by
    rintro (_ | i)
    · exact hv
    · exact (Matrix.linearIndependent_rows_of_isUnit hu).ne_zero i
  have h := primal_grid (DualCount.extra A v) hn (DualCount.extra_surplus A hu v hv)
  rw [Fintype.prod_option] at h
  change ¬ WangYang.Killed 5 ((∏ i : I, X i) *
    (WangYang.lin v * ∏ i, WangYang.lin (A i))) at h
  rwa [mul_comm (WangYang.lin v), ← mul_assoc] at h

/-- Points avoiding all the prescribed input and output values. -/
abbrev witnesses (A : Matrix I I (ZMod 5)) (a b : I → ZMod 5) : Set (I → ZMod 5) :=
  GridTransfer.allowed A a b

omit [DecidableEq I] in
theorem mem_witnesses (A : Matrix I I (ZMod 5)) (a b x : I → ZMod 5) :
    x ∈ witnesses A a b ↔ (∀ i, x i ≠ a i) ∧ ∀ i, A.mulVec x i ≠ b i := Iff.rfl

/-- Affine matrix avoidance, with arbitrary offsets. -/
theorem matrix_avoid (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det)
    (a b : I → ZMod 5) :
    ∃ x : I → ZMod 5, (∀ i, x i ≠ a i) ∧ ∀ i, A.mulVec x i ≠ b i :=
  GridTransfer.avoid A (matrix_survives A hA) a b

/-- The original homogeneous conclusion at five. -/
theorem matrix_nowhere_zero (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det) :
    ∃ x y : I → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  obtain ⟨x,hx,hy⟩ := matrix_avoid A hA 0 0
  exact ⟨x,A.mulVec x,hx,hy,rfl⟩

/-- One additional proper affine hyperplane can also be avoided. -/
theorem matrix_avoid_extra (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det)
    (a b v : I → ZMod 5) (hv : v ≠ 0) (c : ZMod 5) :
    ∃ x : I → ZMod 5, (∀ i, x i ≠ a i) ∧ (∀ i, A.mulVec x i ≠ b i) ∧
      ∑ i, v i * x i ≠ c := by
  obtain ⟨x,⟨hx,hy⟩,hz⟩ :=
    GridTransfer.avoid_extra A v (matrix_survives_extra A hA v hv) a b c
  exact ⟨x,hx,hy,hz⟩

/-- Every ambient point is an affine combination of witnesses. -/
theorem matrix_combination (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det)
    (a b y : I → ZMod 5) :
    ∃ c : witnesses A a b → ZMod 5, ∑ x, c x = 1 ∧ ∑ x, c x • x.val = y := by
  rcases isEmpty_or_nonempty I with hempty | hne
  · obtain ⟨x,hx⟩ := matrix_avoid A hA a b
    let u : witnesses A a b := ⟨x,hx⟩
    exact ⟨Pi.single u 1, by simp [Pi.single_apply], Subsingleton.elim _ _⟩
  exact GridTransfer.affine_span A (matrix_survives_extra A hA) a b y

/-- The witnesses affinely span the entire space. -/
theorem matrix_affine_span (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det)
    (a b : I → ZMod 5) :
    affineSpan (ZMod 5) (witnesses A a b) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨c,hs,hy⟩ := matrix_combination A hA a b y
  have hm := affineCombination_mem_affineSpan hs
    (Subtype.val : witnesses A a b → (I → ZMod 5))
  rw [univ.affineCombination_eq_linear_combination _ _ hs, hy, Subtype.range_val] at hm
  exact hm

/-- The witnesses determine every polynomial of total degree at most one. -/
theorem matrix_interpolation (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det)
    (a b : I → ZMod 5) (P Q : MvPolynomial I (ZMod 5))
    (hp : P.totalDegree ≤ 1) (hq : Q.totalDegree ≤ 1)
    (he : ∀ x ∈ witnesses A a b, eval x P = eval x Q) : P = Q := by
  rcases isEmpty_or_nonempty I with hempty | hne
  · obtain ⟨x,hx⟩ := matrix_avoid A hA a b
    have eq := he x hx
    rw [eq_C_of_isEmpty P, eq_C_of_isEmpty Q, eval_C, eval_C] at eq
    rw [eq_C_of_isEmpty P, eq_C_of_isEmpty Q, eq]
  exact GridTransfer.polynomial_injective A (matrix_survives_extra A hA) a b P Q hp hq he

/-- Write `2n = 3a + r`, where `0 ≤ r < 3`. There are at least
`4^a * (r+1)` witnesses, and also at least `n+1` by interpolation. -/
theorem matrix_count (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det)
    (a b : I → ZMod 5) :
    max (Fintype.card I + 1)
      (4 ^ (2 * Fintype.card I / 3) * (2 * Fintype.card I % 3 + 1)) ≤
        Fintype.card (witnesses A a b) := by
  apply max_le
  · rcases isEmpty_or_nonempty I with hempty | hne
    · obtain ⟨x,hx⟩ := matrix_avoid A hA a b
      rw [Fintype.card_eq_zero, zero_add]
      exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
    exact GridTransfer.affine_card A (matrix_survives_extra A hA) a b
  · have hc := GridTransfer.count A (matrix_survives A hA) a b
    let n := Fintype.card I
    change GridTransfer.gridMin 3 (3 * n - n) ≤ _ at hc
    rw [show 3 * n - n = 2 * n by omega] at hc
    exact hc

/-- Equivalent integral forms of two exponential lower bounds. -/
theorem matrix_powers (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det)
    (a b : I → ZMod 5) :
    16 ^ Fintype.card I ≤ (Fintype.card (witnesses A a b)) ^ 3 ∧
    5 ^ Fintype.card I ≤ (Fintype.card (witnesses A a b)) ^ 2 :=
  GridTransfer.square_card A (matrix_survives A hA) a b

/-- The same integer bound with `2n-1` accounts for the extra exclusion. -/
theorem matrix_count_extra (A : Matrix I I (ZMod 5)) (hA : IsUnit A.det)
    (a b v : I → ZMod 5) (hv : v ≠ 0) (c : ZMod 5) :
    4 ^ ((2 * Fintype.card I - 1) / 3) * ((2 * Fintype.card I - 1) % 3 + 1) ≤
      Fintype.card {x : I → ZMod 5 // x ∈ witnesses A a b ∧ ∑ i, v i * x i ≠ c} := by
  have hc := GridTransfer.count_extra A v (matrix_survives_extra A hA v hv) a b c
  let n := Fintype.card I
  change GridTransfer.gridMin 3 (3 * n - (n + 1)) ≤ _ at hc
  rw [show 3 * n - (n + 1) = 2 * n - 1 by omega] at hc
  exact hc

#print axioms list_avoid
#print axioms matrix_survives
#print axioms matrix_survives_extra
#print axioms matrix_avoid
#print axioms matrix_nowhere_zero
#print axioms matrix_avoid_extra
#print axioms matrix_combination
#print axioms matrix_affine_span
#print axioms matrix_interpolation
#print axioms matrix_count
#print axioms matrix_powers
#print axioms matrix_count_extra

end AJT.Graded
end
