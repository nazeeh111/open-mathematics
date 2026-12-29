import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Counting the columns of a graph matrix

The two blocks of the relation matrix are independent families, even after
adding one more row to the original square matrix. At most dim U columns
of either block can belong to U. A separate argument excludes a single
missing label for every matrix with no zero row.
-/

noncomputable section
namespace AJT.DualCount

open Finset Module

section Count

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Count labels, including repeated vectors with different indices. -/
def outside [Fintype ι] (E : ι → V) (U : Submodule K V) : ℕ := by
  classical
  exact (univ.filter (fun j => E j ∉ U)).card

/-- Restrict the independent family to the labels inside the subspace. -/
theorem independent_count [Fintype ι] [FiniteDimensional K V]
    (E : ι → V) (h : LinearIndependent K E) (U : Submodule K V) :
    Fintype.card ι ≤ outside E U + finrank K U := by
  classical
  let t := univ.filter (fun j => E j ∈ U)
  let v : t → U := fun j => ⟨E j, (mem_filter.mp j.property).2⟩
  have hi : LinearIndependent K v :=
    LinearIndependent.of_comp U.subtype (h.comp (fun j : t => j.val) Subtype.val_injective)
  have hdim : t.card ≤ finrank K U := by
    rw [← Fintype.card_coe]
    exact hi.fintype_card_le_finrank
  have ht : t.card + outside E U = Fintype.card ι :=
    card_filter_add_card_filter_not (s := univ) (fun j => E j ∈ U)
  omega

theorem outside_sum [Fintype ι] [Fintype κ] (E : ι ⊕ κ → V) (U : Submodule K V) :
    outside E U = outside (E ∘ Sum.inl) U + outside (E ∘ Sum.inr) U := by
  unfold outside
  rw [card_filter, Fintype.sum_sum_type, card_filter, card_filter]
  rfl

/-- The two index types need not have the same cardinality. -/
theorem two_independent [Fintype ι] [Fintype κ] [FiniteDimensional K V]
    (E : ι ⊕ κ → V) (hl : LinearIndependent K (E ∘ Sum.inl))
    (hr : LinearIndependent K (E ∘ Sum.inr)) (U : Submodule K V) :
    Fintype.card ι + Fintype.card κ ≤ outside E U + 2 * finrank K U := by
  rw [outside_sum]
  have hl' := independent_count _ hl U
  have hr' := independent_count _ hr U
  omega

/-- Every subspace misses at least twice its codimension in two bases. -/
theorem two_bases [Fintype ι] [Fintype κ] [FiniteDimensional K V]
    (b : Basis ι K V) (c : Basis κ K V) (U : Submodule K V) :
    2 * (finrank K V - finrank K U) ≤ outside (Sum.elim b c) U := by
  have h := two_independent (Sum.elim b c) b.linearIndependent c.linearIndependent U
  rw [← finrank_eq_card_basis b, ← finrank_eq_card_basis c] at h
  omega

end Count

variable {K I J R : Type} [Field K]

/-- The column order agrees with the graph used in the coefficient transfer. -/
def columns [DecidableEq R] (A : R → J → K) (x : J ⊕ R) (i : R) : K :=
  Sum.elim (fun j => -A i j) (fun j => if j = i then 1 else 0) x

section Rectangular

variable [Fintype R] [DecidableEq R]

private lemma expand (A : R → J → K) (v : R → K) :
    ∑ k, v k • columns A (.inr k) = v := by
  funext i
  simp [sum_apply, columns, smul_eq_mul, mul_ite]

private lemma right_independent (A : R → J → K) :
    LinearIndependent K (columns A ∘ Sum.inr) := by
  refine Fintype.linearIndependent_iff.mpr fun v hv i => ?_
  exact congrFun ((expand A v).symm.trans hv) i

/-- A missing identity column must be accompanied by a second missing
column. Otherwise a nonzero entry of the corresponding row expresses
that identity column using columns in U. -/
theorem two_outside [Fintype J] (A : R → J → K) (hA : ∀ i, A i ≠ 0)
    (U : Submodule K (R → K)) (hU : U ≠ ⊤) : 2 ≤ outside (columns A) U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, columns A (.inr i) ∉ U := by
    by_contra! h
    apply hU
    apply top_unique
    intro x _
    rw [← expand A x]
    exact U.sum_mem fun k _ => U.smul_mem _ (h k)
  by_contra h
  have all (x : J ⊕ R) (hx : x ≠ .inr i) : columns A x ∈ U := by
    by_contra hx'
    exact h (one_lt_card.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx'⟩, .inr i,
      mem_filter.mpr ⟨mem_univ _, hi⟩, hx⟩)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hA i)
  let f : R → K := fun k => -A k j
  have total : (∑ k, f k • columns A (.inr k)) ∈ U := by
    rw [expand]
    exact all (.inl j) (by simp)
  rw [← add_sum_erase _ _ (mem_univ i)] at total
  have rest : (∑ k ∈ univ.erase i, f k • columns A (.inr k)) ∈ U := by
    apply U.sum_mem
    intro k hk
    exact U.smul_mem _ (all (.inr k) (fun e => (mem_erase.mp hk).1 (Sum.inr.inj e)))
  have term := U.sub_mem total rest
  rw [add_sub_cancel_right] at term
  exact hi ((U.smul_mem_iff (show f i ≠ 0 from neg_ne_zero.mpr hj)).mp term)

end Rectangular

variable [Fintype I] [DecidableEq I]

private lemma row_nonzero (A : Matrix I I K) (hA : IsUnit A) (i : I) : A i ≠ 0 := by
  intro h
  have e : Pi.single i (1 : K) = (0 : I → K) := by
    apply Matrix.vecMul_injective_of_isUnit hA
    change Matrix.vecMul (Pi.single i (1 : K)) A = Matrix.vecMul 0 A
    rw [Matrix.single_one_vecMul, Matrix.zero_vecMul]
    exact h
  simpa using congrFun e i

/-- Any block retaining the rows of an invertible matrix has independent
columns. Restrict a vanishing relation to the retained rows. -/
private lemma left_independent [DecidableEq R] (A : Matrix I I K) (hA : IsUnit A)
    (B : R → I → K) (s : I → R) (hs : ∀ i, B (s i) = A i) :
    LinearIndependent K (columns B ∘ Sum.inl) := by
  refine Fintype.linearIndependent_iff.mpr fun v hv j => ?_
  have hz : A.mulVec v = A.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    simpa [sum_apply, columns, smul_eq_mul, hs, mul_comm, Matrix.mulVec,
      dotProduct, Finset.sum_neg_distrib] using congrFun hv (s i)
  exact congrFun (Matrix.mulVec_injective_of_isUnit hA hz) j

/-- The extra row has index none. The original rows have indices some i. -/
def extra (A : Matrix I I K) (L : I → K) (i : Option I) : I → K :=
  i.elim L A

theorem graph_nonzero (A : Matrix I I K) (hA : IsUnit A) (j : I ⊕ I) :
    columns A j ≠ 0 := by
  cases j with
  | inl j => exact (left_independent A hA A id (fun _ => rfl)).ne_zero j
  | inr j => exact (right_independent A).ne_zero j

theorem extra_nonzero (A : Matrix I I K) (hA : IsUnit A) (L : I → K)
    (j : I ⊕ Option I) : columns (extra A L) j ≠ 0 := by
  cases j with
  | inl j => exact (left_independent A hA (extra A L) some (fun _ => rfl)).ne_zero j
  | inr j => exact (right_independent (extra A L)).ne_zero j

/-- The original relation matrix has deficiency zero. -/
theorem graph_bounds (A : Matrix I I K) (hA : IsUnit A) (U : Submodule K (I → K)) :
    2 * (finrank K (I → K) - finrank K U) ≤ outside (columns A) U ∧
      (U ≠ ⊤ → 2 ≤ outside (columns A) U) := by
  refine ⟨?_, two_outside A (row_nonzero A hA) U⟩
  have := two_independent (columns A)
    (left_independent A hA A id (fun _ => rfl)) (right_independent A) U
  rw [finrank_pi]
  omega

/-- The relation matrix with one nonzero extra row has deficiency at
most one, and every proper subspace misses at least two labels. -/
theorem extra_bounds (A : Matrix I I K) (hA : IsUnit A) (L : I → K) (hL : L ≠ 0)
    (U : Submodule K (Option I → K)) :
    2 * (finrank K (Option I → K) - finrank K U) ≤ outside (columns (extra A L)) U + 1 ∧
      (U ≠ ⊤ → 2 ≤ outside (columns (extra A L)) U) := by
  constructor
  · have h := two_independent (columns (extra A L))
      (left_independent A hA (extra A L) some (fun _ => rfl)) (right_independent _) U
    rw [Fintype.card_option] at h
    rw [finrank_pi, Fintype.card_option]
    omega
  · apply two_outside
    intro i
    cases i with
    | none => exact hL
    | some i => exact row_nonzero A hA i

/-- Forgetting the extra coordinate sends the extra identity column to
zero and leaves exactly the original two bases as nonzero columns. -/
theorem projected_outside (A : Matrix I I K) (L : I → K) (U : Submodule K (I → K)) :
    outside (fun j i => columns (extra A L) j (some i)) U = outside (columns A) U := by
  classical
  have zeroCol : (fun i => columns (extra A L) (.inr none) (some i)) = 0 := by
    funext i
    simp [columns]
  have rightCol (j : I) :
      (fun i => columns (extra A L) (.inr (some j)) (some i)) = columns A (.inr j) := by
    funext i
    simp [columns]
  unfold outside
  rw [card_filter, card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [zeroCol, rightCol, U.zero_mem, not_true_eq_false, if_false, zero_add]
  rfl

/-- In the extra-row case the line to project along can be chosen explicitly. -/
theorem projected_bounds (A : Matrix I I K) (hA : IsUnit A) (L : I → K)
    (U : Submodule K (I → K)) :
    2 * (finrank K (I → K) - finrank K U) ≤
      outside (fun j i => columns (extra A L) j (some i)) U := by
  rw [projected_outside]
  exact (graph_bounds A hA U).1

#print axioms two_independent
#print axioms two_bases
#print axioms two_outside
#print axioms graph_nonzero
#print axioms extra_nonzero
#print axioms graph_bounds
#print axioms extra_bounds
#print axioms projected_bounds

end AJT.DualCount
end
