import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A common transfer from comparisons of stacked matrices

For a component assignment `c : C` and the rest of the exterior word `u : U`,
`B c u` has `k = Fintype.card I` rows. The column type `J` can include minor
indices. The test compares the stacks at two words by horizontal concatenation.

If a block has full row rank on the left, its concatenated rows form a
basis for every passing pair. Restriction to the left half determines the
coefficients uniquely, so they work for all passing right halves at once.
-/

open Finset Matrix
open scoped Classical
noncomputable section
namespace Direct.Section.Transfer

variable {C U I J : Type*}

/-- Dimension of the rational span of all rows. -/
def rowRank (A : Matrix I J ℚ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range A.row))

/-- All assignments are stacked using the same column index. -/
def stack (A : C → Matrix I J ℚ) : Matrix (C × I) J ℚ :=
  of fun x => A x.1 x.2

/-- Horizontal concatenation, with the summands labelling the two halves. -/
def pair (A B : Matrix I J ℚ) : Matrix I (J ⊕ J) ℚ :=
  of fun i => Sum.elim (A i) (B i)

def joint (B : C → U → Matrix I J ℚ) (u v : U) : Matrix (C × I) (J ⊕ J) ℚ :=
  stack fun c => pair (B c u) (B c v)

private theorem in_stack (A : C → Matrix I J ℚ) (c : C) :
    Submodule.span ℚ (Set.range (A c).row) ≤ Submodule.span ℚ (Set.range (stack A).row) := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨(c, i), rfl⟩

variable [Fintype I]

theorem full_iff (A : Matrix I J ℚ) :
    rowRank A = Fintype.card I ↔ LinearIndependent ℚ A.row :=
  eq_comm.trans linearIndependent_iff_card_eq_finrank_span.symm

/-- No two left multipliers can agree on a full row basis. -/
theorem cancel_full {L : Type*} {A : Matrix I J ℚ} (full : rowRank A = Fintype.card I)
    {D E : Matrix L I ℚ} (eq : D * A = E * A) : D = E := by
  have inj := Matrix.vecMul_injective_iff.mpr ((full_iff A).mp full)
  refine Matrix.ext fun i j => congrFun (inj (a₁ := D i) (a₂ := E i) ?_) j
  exact congrArg (fun M : Matrix L J ℚ => M i) eq

private theorem full_pair {A : Matrix I J ℚ} (full : rowRank A = Fintype.card I)
    (B : Matrix I J ℚ) : rowRank (pair A B) = Fintype.card I := by
  apply (full_iff _).mpr
  apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Sum.inl : J → J ⊕ J))
  exact (full_iff A).mp full

variable [Fintype J]

/-- If a stack contains a full block and has at most that rank, all its
blocks are left multiples of the full block. -/
theorem stack_factor {A : C → Matrix I J ℚ} {c₀ : C}
    (full : rowRank (A c₀) = Fintype.card I) (low : rowRank (stack A) ≤ Fintype.card I)
    (c : C) : ∃ D : Matrix I I ℚ, A c = D * A c₀ := by
  have spaces := Submodule.eq_of_le_of_finrank_le (in_stack A c₀) (low.trans full.ge)
  have rows : ∀ i, ∃ w, (A c₀).vecMulLinear w = A c i := by
    intro i
    change A c i ∈ LinearMap.range (A c₀).vecMulLinear
    rw [range_vecMulLinear, spaces]
    exact Submodule.subset_span ⟨(c, i), rfl⟩
  choose w hw using rows
  exact ⟨of w, Matrix.ext fun i j => (congrFun (hw i) j).symm⟩

theorem stack_bound {A : C → Matrix I J ℚ} {P : Matrix I J ℚ} {D : C → Matrix I I ℚ}
    (law : ∀ c, A c = D c * P) : rowRank (stack A) ≤ rowRank P := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨c, i⟩, rfl⟩
  change A c i ∈ Submodule.span ℚ (Set.range P.row)
  rw [law c, ← range_vecMulLinear]
  exact ⟨D c i, rfl⟩

variable {B : C → U → Matrix I J ℚ} {c₀ : C} {u₀ : U}

private theorem pair_factor (full : rowRank (B c₀ u₀) = Fintype.card I)
    {v : U} (pass : rowRank (joint B u₀ v) ≤ Fintype.card I) (c : C) :
    ∃ D : Matrix I I ℚ, B c u₀ = D * B c₀ u₀ ∧ B c v = D * B c₀ v := by
  obtain ⟨D, h⟩ := stack_factor (A := fun d => pair (B d u₀) (B d v)) (c₀ := c₀)
    (full_pair full _) pass c
  exact ⟨D, Matrix.ext fun i j => congrArg (fun M => M i (Sum.inl j)) h,
    Matrix.ext fun i j => congrArg (fun M => M i (Sum.inr j)) h⟩

variable [DecidableEq I]

/-- The same normalized coefficients work at every passing word. -/
structure Common (B : C → U → Matrix I J ℚ) (c₀ : C) (u₀ : U)
    (D : C → Matrix I I ℚ) : Prop where
  full : rowRank (B c₀ u₀) = Fintype.card I
  normalized : D c₀ = 1
  baseRank : rowRank (stack fun c => B c u₀) = Fintype.card I
  base : ∀ c, B c u₀ = D c * B c₀ u₀
  test : ∀ u, rowRank (joint B u₀ u) ≤ Fintype.card I ↔ ∀ c, B c u = D c * B c₀ u

/-- A single family of coefficients gives exactly the passing comparisons.
The family is fixed by the base, even if a later comparison has low rank
on its right half. -/
theorem common_transfer (full : rowRank (B c₀ u₀) = Fintype.card I)
    (some_pass : ∃ v, rowRank (joint B u₀ v) ≤ Fintype.card I) :
    ∃ D, Common B c₀ u₀ D := by
  obtain ⟨v, hv⟩ := some_pass
  choose D hd using pair_factor full hv
  have base : ∀ c, B c u₀ = D c * B c₀ u₀ := fun c => (hd c).1
  refine ⟨D, full, cancel_full full ((base c₀).symm.trans (Matrix.one_mul _).symm), ?_, base, ?_⟩
  · exact (stack_bound (A := fun c => B c u₀) base).antisymm
      (Submodule.finrank_mono (in_stack (fun c => B c u₀) c₀)) |>.trans full
  intro u
  constructor
  · intro pass c
    obtain ⟨E, left, right⟩ := pair_factor full pass c
    rw [cancel_full full (left.symm.trans (base c))] at right
    exact right
  · intro law
    refine le_trans (stack_bound (A := fun c => pair (B c u₀) (B c u))
      (P := pair (B c₀ u₀) (B c₀ u)) (D := D) ?_) (full_pair full _).le
    intro c
    refine Matrix.ext fun i j => ?_
    cases j with
    | inl j => exact congrArg (fun M => M i j) (base c)
    | inr j => exact congrArg (fun M => M i j) (law c)

variable {D : C → Matrix I I ℚ}

omit [Fintype J] in
theorem Common.unique (h : Common B c₀ u₀ D) {E : C → Matrix I I ℚ}
    (law : ∀ c, B c u₀ = E c * B c₀ u₀) : D = E :=
  funext fun c => cancel_full h.full ((h.base c).symm.trans (law c))

/-- Full row rank of a product with a square left factor detects both
invertibility of that factor and full row rank of the right factor. -/
theorem full_mul_iff (M : Matrix I I ℚ) (A : Matrix I J ℚ) :
    rowRank (M * A) = Fintype.card I ↔ IsUnit M ∧ rowRank A = Fintype.card I := by
  constructor
  · intro prod
    have hi : LinearIndependent ℚ M.row :=
      LinearIndependent.of_comp A.vecMulLinear ((full_iff _).mp prod)
    refine ⟨Matrix.vecMul_injective_iff_isUnit.mp (Matrix.vecMul_injective_iff.mpr hi), ?_⟩
    have le : rowRank (M * A) ≤ rowRank A := by
      apply Submodule.finrank_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [← range_vecMulLinear]
      exact ⟨M i, rfl⟩
    exact le_antisymm (finrank_range_le_card A.row) (prod.ge.trans le)
  · rintro ⟨unit, full⟩
    have hi := Matrix.vecMul_injective_iff.mp (Matrix.vecMul_injective_iff_isUnit.mpr unit)
    exact (full_iff _).mpr (hi.map' A.vecMulLinear (LinearMap.ker_eq_bot.mpr
      (Matrix.vecMul_injective_iff.mpr ((full_iff A).mp full))))

/-- At a passing word containing a full block, the full blocks correspond
exactly to the invertible transfers. Blocks agree iff their transfers agree. -/
theorem Common.propagate (h : Common B c₀ u₀ D) {u : U}
    (pass : rowRank (joint B u₀ u) ≤ Fintype.card I)
    (one_full : ∃ c, rowRank (B c u) = Fintype.card I) :
    (∀ c, rowRank (B c u) = Fintype.card I ↔ IsUnit (D c)) ∧
    ∀ c d, B c u = B d u ↔ D c = D d := by
  have law := (h.test u).mp pass
  obtain ⟨a, ha⟩ := one_full
  rw [law a, full_mul_iff] at ha
  constructor
  · intro c
    rw [law c, full_mul_iff, and_iff_left ha.2]
  · intro c d
    rw [law c, law d]
    exact ⟨cancel_full ha.2, fun e => by rw [e]⟩

end Direct.Section.Transfer
