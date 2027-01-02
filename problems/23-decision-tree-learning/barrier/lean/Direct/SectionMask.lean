import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Comparing two stacks of section matrices

The blocks of a stack are indexed by the assignments to a component.
At a fixed remaining internal word, all the blocks have the same exterior
multiplier. If the whole stack has rank at most `k`, multiplication is
either injective on its row space or sends that space below rank `k`.
In the latter case every thresholded block vanishes. At the last stage,
where `k` is the number of columns, the test uses the plain blocks instead.

Ranks here are dimensions of spans of rational rows. The comparison uses
actual horizontal concatenation, with a separate multiplier for each side.
-/

noncomputable section
namespace Direct.Section.Mask

open Module

variable {C I J K : Type}

/-- The subspace spanned by all rows, including rows of different blocks
when applied to a stack. -/
def rows (A : Matrix I J ℚ) : Submodule ℚ (J → ℚ) :=
  Submodule.span ℚ (Set.range A.row)

def rowRank (A : Matrix I J ℚ) : ℕ := finrank ℚ (rows A)

theorem row_mem (A : Matrix I J ℚ) (i : I) : A.row i ∈ rows A :=
  Submodule.subset_span ⟨i, rfl⟩

theorem rows_le {A : Matrix I J ℚ} {S : Submodule ℚ (J → ℚ)}
    (h : ∀ i, A.row i ∈ S) : rows A ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h i

theorem rows_map (A : Matrix I J ℚ) (B : Matrix I K ℚ)
    (f : (J → ℚ) →ₗ[ℚ] (K → ℚ)) (h : ∀ i, f (A.row i) = B.row i) :
    rows B = (rows A).map f := by
  rw [rows, rows, Submodule.map_span, ← Set.range_comp, show f ∘ A.row = B.row from funext h]

theorem rows_mul [Fintype J] (A : Matrix I J ℚ) (P : Matrix J K ℚ) :
    rows (A * P) = (rows A).map P.vecMulLinear :=
  rows_map A _ _ (fun _ => rfl)

theorem finrank_map_eq_of_injOn {S : Submodule ℚ (J → ℚ)}
    {f : (J → ℚ) →ₗ[ℚ] (K → ℚ)} (h : Set.InjOn f S) :
    finrank ℚ (S.map f) = finrank ℚ S := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj h.injective

theorem finrank_map_lt_of_not_injOn [Fintype J] {S : Submodule ℚ (J → ℚ)}
    {f : (J → ℚ) →ₗ[ℚ] (K → ℚ)} (h : ¬ Set.InjOn f S) :
    finrank ℚ (S.map f) < finrank ℚ S := by
  have hk : LinearMap.ker (f.domRestrict S) ≠ ⊥ := by
    intro hker
    exact h (Set.injOn_iff_injective.mpr (LinearMap.ker_eq_bot.mp hker))
  have hp := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hk)
  have hsum := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hsum
  exact hsum ▸ Nat.lt_add_of_pos_right hp

theorem rowRank_mul_le [Fintype J] (A : Matrix I J ℚ) (P : Matrix J K ℚ) :
    rowRank (A * P) ≤ rowRank A := by
  rw [rowRank, rows_mul]
  exact Submodule.finrank_map_le _ _

theorem rowRank_mul_eq [Fintype J] {A : Matrix I J ℚ} {P : Matrix J K ℚ}
    (h : Set.InjOn P.vecMulLinear (rows A)) : rowRank (A * P) = rowRank A := by
  rw [rowRank, rows_mul]
  exact finrank_map_eq_of_injOn h

/-- Horizontal concatenation of two matrices with the same row indices. -/
def pair (A B : Matrix I J ℚ) : Matrix I (J ⊕ J) ℚ :=
  Matrix.of fun i => Sum.elim (A i) (B i)

theorem rowRank_pair_self (A : Matrix I J ℚ) :
    rowRank (pair A A) = rowRank A := by
  let f := LinearMap.funLeft ℚ ℚ (Sum.elim (id : J → J) id)
  have hm : rows (pair A A) = (rows A).map f := by
    apply rows_map
    intro i
    funext j
    cases j <;> rfl
  rw [rowRank, hm]
  apply finrank_map_eq_of_injOn
  intro x _ y _ h
  exact funext fun j => congrFun h (Sum.inl j)

/-- The two sides are acted upon independently. -/
private def pairMap [Fintype J] (P Q : Matrix J J ℚ) :
    ((J ⊕ J) → ℚ) →ₗ[ℚ] ((J ⊕ J) → ℚ) :=
  LinearMap.pi (Sum.elim
    (fun j => (LinearMap.proj j).comp (P.vecMulLinear.comp (LinearMap.funLeft ℚ ℚ Sum.inl)))
    (fun j => (LinearMap.proj j).comp (Q.vecMulLinear.comp (LinearMap.funLeft ℚ ℚ Sum.inr))))

private theorem rows_pair_mul [Fintype J] (A B : Matrix I J ℚ) (P Q : Matrix J J ℚ) :
    rows (pair (A * P) (B * Q)) = (rows (pair A B)).map (pairMap P Q) := by
  apply rows_map
  intro i
  funext j
  cases j <;> rfl

theorem rowRank_pair_mul_le [Fintype J] (A B : Matrix I J ℚ) (P Q : Matrix J J ℚ) :
    rowRank (pair (A * P) (B * Q)) ≤ rowRank (pair A B) := by
  rw [rowRank, rows_pair_mul]
  exact Submodule.finrank_map_le _ _

/-- Injectivity is needed only on the respective row spaces. -/
theorem rowRank_pair_mul_eq [Fintype J] {A B : Matrix I J ℚ} {P Q : Matrix J J ℚ}
    (hP : Set.InjOn P.vecMulLinear (rows A)) (hQ : Set.InjOn Q.vecMulLinear (rows B)) :
    rowRank (pair (A * P) (B * Q)) = rowRank (pair A B) := by
  have left : ∀ x ∈ rows (pair A B), x ∘ Sum.inl ∈ rows A := by
    intro x hx
    rw [rows_map (pair A B) A (LinearMap.funLeft ℚ ℚ Sum.inl) (fun _ => rfl)]
    exact ⟨x, hx, rfl⟩
  have right : ∀ x ∈ rows (pair A B), x ∘ Sum.inr ∈ rows B := by
    intro x hx
    rw [rows_map (pair A B) B (LinearMap.funLeft ℚ ℚ Sum.inr) (fun _ => rfl)]
    exact ⟨x, hx, rfl⟩
  rw [rowRank, rows_pair_mul]
  apply finrank_map_eq_of_injOn
  intro x hx y hy h
  funext j
  cases j with
  | inl i =>
      exact congrFun (hP (left _ hx) (left _ hy) (funext fun a => congrFun h (.inl a))) i
  | inr i =>
      exact congrFun (hQ (right _ hx) (right _ hy) (funext fun a => congrFun h (.inr a))) i

/-- Vertical concatenation, indexed by a block and then a row within the block. -/
def stack (L : C → Matrix I J ℚ) : Matrix (C × I) J ℚ :=
  Matrix.of fun ci => L ci.1 ci.2

theorem rows_block_le (L : C → Matrix I J ℚ) (c : C) :
    rows (L c) ≤ rows (stack L) :=
  rows_le fun i => row_mem (stack L) (c, i)

variable [Fintype J]

/-- Below the final stage keep exactly the blocks reaching rank `k`. -/
def gate (k : ℕ) (A : Matrix I J ℚ) : Matrix I J ℚ :=
  if k = Fintype.card J ∨ k ≤ rowRank A then A else 0

@[simp] theorem gate_final (A : Matrix I J ℚ) : gate (Fintype.card J) A = A := by
  simp [gate]

def filtered (k : ℕ) (L : C → Matrix I J ℚ) : Matrix (C × I) J ℚ :=
  stack fun c => gate k (L c)

def observed (k : ℕ) (L : C → Matrix I J ℚ) (P : Matrix J J ℚ) : Matrix (C × I) J ℚ :=
  filtered k fun c => L c * P

@[simp] theorem filtered_final (L : C → Matrix I J ℚ) :
    filtered (Fintype.card J) L = stack L := by
  simp [filtered]

@[simp] theorem observed_final (L : C → Matrix I J ℚ) (P : Matrix J J ℚ) :
    observed (Fintype.card J) L P = stack L * P := by
  rw [observed, filtered_final]
  rfl

theorem rows_filtered_le (k : ℕ) (L : C → Matrix I J ℚ) :
    rows (filtered k L) ≤ rows (stack L) := by
  apply rows_le
  rintro ⟨c, i⟩
  change (gate k (L c)).row i ∈ rows (stack L)
  unfold gate
  split
  · exact row_mem (stack L) (c, i)
  · exact (rows (stack L)).zero_mem

theorem rowRank_filtered_le (k : ℕ) (L : C → Matrix I J ℚ) :
    rowRank (filtered k L) ≤ rowRank (stack L) :=
  Submodule.finrank_mono (rows_filtered_le k L)

theorem gate_mul_of_injOn (k : ℕ) {A : Matrix I J ℚ} {P : Matrix J J ℚ}
    (h : Set.InjOn P.vecMulLinear (rows A)) :
    gate k (A * P) = gate k A * P := by
  simp only [gate, rowRank_mul_eq h]
  split <;> simp

theorem observed_of_injOn (k : ℕ) {L : C → Matrix I J ℚ} {P : Matrix J J ℚ}
    (h : Set.InjOn P.vecMulLinear (rows (stack L))) :
    observed k L P = filtered k L * P := by
  have he (c : C) : gate k (L c * P) = gate k (L c) * P :=
    gate_mul_of_injOn k (h.mono (rows_block_le L c))
  simp only [observed, filtered, he]
  rfl

/-- The common space can be any subspace containing the rows. -/
theorem rowRank_mul_lt_of_not_injOn {k : ℕ} {A : Matrix I J ℚ} {P : Matrix J J ℚ}
    {S : Submodule ℚ (J → ℚ)} (sub : rows A ≤ S) (dim : finrank ℚ S ≤ k)
    (hP : ¬ Set.InjOn P.vecMulLinear S) : rowRank (A * P) < k := by
  rw [rowRank, rows_mul]
  exact (Submodule.finrank_mono (Submodule.map_mono sub)).trans_lt
    ((finrank_map_lt_of_not_injOn hP).trans_le dim)

/-- Failure of injectivity sends every block strictly below the threshold. -/
theorem block_rank_lt_of_not_injOn {k : ℕ} {L : C → Matrix I J ℚ} {P : Matrix J J ℚ}
    (hL : rowRank (stack L) ≤ k) (hP : ¬ Set.InjOn P.vecMulLinear (rows (stack L)))
    (c : C) : rowRank (L c * P) < k :=
  rowRank_mul_lt_of_not_injOn (rows_block_le L c) hL hP

theorem observed_zero_of_not_injOn {k : ℕ} {L : C → Matrix I J ℚ} {P : Matrix J J ℚ}
    (hk : k ≠ Fintype.card J) (hL : rowRank (stack L) ≤ k)
    (hP : ¬ Set.InjOn P.vecMulLinear (rows (stack L))) : observed k L P = 0 := by
  have he (c : C) : gate k (L c * P) = 0 := by
    simp [gate, hk, not_le.mpr (block_rank_lt_of_not_injOn hL hP c)]
  simp only [observed, filtered, he]
  rfl

/-- Even for a singular exterior matrix, one right multiplier works on the whole
filtered stack. It is either the original matrix or zero. -/
theorem observed_factor {k : ℕ} {L : C → Matrix I J ℚ} (hL : rowRank (stack L) ≤ k)
    (P : Matrix J J ℚ) :
    ∃ R : Matrix J J ℚ, (R = P ∨ R = 0) ∧ observed k L P = filtered k L * R := by
  by_cases hk : k = Fintype.card J
  · exact ⟨P, Or.inl rfl, by simp [hk]⟩
  by_cases hp : Set.InjOn P.vecMulLinear (rows (stack L))
  · exact ⟨P, Or.inl rfl, observed_of_injOn k hp⟩
  · exact ⟨0, Or.inr rfl, by rw [observed_zero_of_not_injOn hk hL hp, Matrix.mul_zero]⟩

/-- At two internal words with no rank growth, the observation can only lower
the rank of the comparison. No invertibility is assumed. -/
theorem pair_rank_le {k : ℕ} {L M : C → Matrix I J ℚ}
    (hL : rowRank (stack L) ≤ k) (hM : rowRank (stack M) ≤ k) (P Q : Matrix J J ℚ) :
    rowRank (pair (observed k L P) (observed k M Q)) ≤
      rowRank (pair (filtered k L) (filtered k M)) := by
  obtain ⟨R, _, hR⟩ := observed_factor hL P
  obtain ⟨S, _, hS⟩ := observed_factor hM Q
  rw [hR, hS]
  exact rowRank_pair_mul_le _ _ _ _

/-- At the last stage there is no rank hypothesis or thresholding. -/
theorem pair_rank_final_le (L M : C → Matrix I J ℚ) (P Q : Matrix J J ℚ) :
    rowRank (pair (observed (Fintype.card J) L P) (observed (Fintype.card J) M Q)) ≤
      rowRank (pair (stack L) (stack M)) := by
  rw [observed_final, observed_final]
  exact rowRank_pair_mul_le _ _ _ _

theorem pair_rank_eq_of_injOn (k : ℕ) {L M : C → Matrix I J ℚ} {P Q : Matrix J J ℚ}
    (hP : Set.InjOn P.vecMulLinear (rows (stack L)))
    (hQ : Set.InjOn Q.vecMulLinear (rows (stack M))) :
    rowRank (pair (observed k L P) (observed k M Q)) =
      rowRank (pair (filtered k L) (filtered k M)) := by
  rw [observed_of_injOn k hP, observed_of_injOn k hQ]
  exact rowRank_pair_mul_eq (hP.mono (rows_filtered_le k L)) (hQ.mono (rows_filtered_le k M))

/-- In particular every pair of invertible exterior matrices witnesses the
same rank test as the coefficient stacks. This direction needs no rank cap. -/
theorem pair_rank_eq_of_isUnit [DecidableEq J] (k : ℕ) (L M : C → Matrix I J ℚ)
    {P Q : Matrix J J ℚ} (hP : IsUnit P) (hQ : IsUnit Q) :
    rowRank (pair (observed k L P) (observed k M Q)) =
      rowRank (pair (filtered k L) (filtered k M)) :=
  pair_rank_eq_of_injOn k (Matrix.vecMul_injective_iff_isUnit.mpr hP).injOn
    (Matrix.vecMul_injective_iff_isUnit.mpr hQ).injOn

/-- Agreement on the visible data precludes a positive test even if all
exterior bits may change. -/
theorem pair_rank_le_of_filtered_eq {k : ℕ} {L M : C → Matrix I J ℚ}
    (hL : rowRank (stack L) ≤ k) (hM : rowRank (stack M) ≤ k)
    (he : filtered k L = filtered k M) (P Q : Matrix J J ℚ) :
    rowRank (pair (observed k L P) (observed k M Q)) ≤ k := by
  refine (pair_rank_le hL hM P Q).trans ?_
  rw [he, rowRank_pair_self]
  exact (rowRank_filtered_le k M).trans hM

end Direct.Section.Mask
