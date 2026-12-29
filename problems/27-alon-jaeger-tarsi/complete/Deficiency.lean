import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Choosing a line for the one-extra-copy argument

The labels of a family are counted with multiplicity. The score of a
subspace is its inside count minus twice its dimension. Subtracting the
score of the full space gives the usual deficiency test.
-/

noncomputable section
namespace AJT.Deficiency

open Module Finset

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

def inside (E : ι → V) (U : Submodule K V) : ℕ := by
  classical
  exact (univ.filter (fun j => E j ∈ U)).card

def outside (E : ι → V) (U : Submodule K V) : ℕ := by
  classical
  exact (univ.filter (fun j => E j ∉ U)).card

def score (E : ι → V) (U : Submodule K V) : ℤ :=
  (inside E U : ℤ) - 2 * finrank K U

def Maximizes (E : ι → V) (U : Submodule K V) : Prop :=
  ∀ W : Submodule K V, score E W ≤ score E U

variable (K) in
/-- Every test in the definition of deficiency is at most `k`. -/
def Bounded (E : ι → V) (k : ℕ) : Prop :=
  ∀ U : Submodule K V, 2 * (finrank K V - finrank K U) ≤ outside E U + k

theorem inside_add_outside (E : ι → V) (U : Submodule K V) :
    inside E U + outside E U = Fintype.card ι := by
  classical
  have h : (univ.filter (fun j => E j ∉ U)) = (univ.filter (fun j => E j ∈ U))ᶜ := by
    ext i
    simp
  unfold inside outside
  rw [h, card_add_card_compl]

theorem inside_supermodular (E : ι → V) (U W : Submodule K V) :
    inside E U + inside E W ≤ inside E (U ⊔ W) + inside E (U ⊓ W) := by
  classical
  unfold inside
  rw [← card_union_add_card_inter]
  apply Nat.add_le_add <;> apply card_le_card
  · intro i hi
    simp only [mem_union, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.elim (Submodule.mem_sup_left) (Submodule.mem_sup_right)
  · intro i hi
    simpa [Submodule.mem_inf] using hi

variable (K) in
theorem exists_maximizer (E : ι → V) : ∃ U : Submodule K V, Maximizes E U := by
  classical
  have ex : ∃ n : ℕ, ∃ U : Submodule K V, outside E U + 2 * finrank K U = n :=
    ⟨_, ⊥, rfl⟩
  obtain ⟨U, hU⟩ := Nat.find_spec ex
  refine ⟨U, fun W => ?_⟩
  have hW := Nat.find_min' ex (m := outside E W + 2 * finrank K W) ⟨W, rfl⟩
  have := inside_add_outside E U
  have := inside_add_outside E W
  unfold score
  omega

theorem score_top (E : ι → V) :
    score E (⊤ : Submodule K V) = (Fintype.card ι : ℤ) - 2 * finrank K V := by
  classical
  simp [score, inside, finrank_top]

variable [FiniteDimensional K V]

theorem supermodular (E : ι → V) (U W : Submodule K V) :
    score E U + score E W ≤ score E (U ⊔ W) + score E (U ⊓ W) := by
  have h := inside_supermodular E U W
  have h' := Submodule.finrank_sup_add_finrank_inf_eq U W
  unfold score
  omega

theorem Maximizes.sup {E : ι → V} {U W : Submodule K V}
    (hu : Maximizes E U) (hw : Maximizes E W) : Maximizes E (U ⊔ W) := by
  intro X
  have := supermodular E U W
  have := hu (U ⊓ W)
  have := hw X
  omega

variable (K) in
theorem exists_largest (E : ι → V) :
    ∃ U : Submodule K V, Maximizes E U ∧ ∀ W : Submodule K V, Maximizes E W → W ≤ U := by
  classical
  obtain ⟨X, hX⟩ := exists_maximizer K E
  let P (n : ℕ) := ∃ U : Submodule K V, Maximizes E U ∧ finrank K U = n
  obtain ⟨U, hU, hr⟩ := Nat.findGreatest_spec (P := P) X.finrank_le ⟨X, hX, rfl⟩
  refine ⟨U, hU, fun W hW => ?_⟩
  have h : U = U ⊔ W := Submodule.eq_of_le_of_finrank_le le_sup_left
    ((Nat.le_findGreatest (P := P) (U ⊔ W).finrank_le ⟨_, hU.sup hW, rfl⟩).trans hr.ge)
  exact sup_eq_left.mp h.symm

theorem score_le_iff (E : ι → V) (U : Submodule K V) (k : ℕ) :
    score E U ≤ score E (⊤ : Submodule K V) + k ↔
      2 * (finrank K V - finrank K U) ≤ outside E U + k := by
  rw [score_top, score]
  have := inside_add_outside E U
  have := U.finrank_le
  omega

theorem bounded_iff (E : ι → V) (k : ℕ) :
    Bounded K E k ↔ ∀ U : Submodule K V, score E U ≤ score E (⊤ : Submodule K V) + k := by
  exact forall_congr' fun U => (score_le_iff E U k).symm

theorem bounded_zero_iff (E : ι → V) :
    Bounded K E 0 ↔ Maximizes E (⊤ : Submodule K V) := by
  simp [bounded_iff, Maximizes]

/-- For deficiency at most one there is a direction whose containing
subspaces already satisfy all the deficiency-zero tests. -/
theorem exists_direction [Nontrivial V] {E : ι → V} (h : Bounded K E 1) :
    ∃ v : V, v ≠ 0 ∧ ∀ U : Submodule K V, v ∈ U →
      2 * (finrank K V - finrank K U) ≤ outside E U := by
  by_cases hz : Bounded K E 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, fun U _ => by simpa using hz U⟩
  obtain ⟨T, hT, ht⟩ := exists_largest K E
  have hn : T ≠ ⊤ := by
    intro he
    exact hz ((bounded_zero_iff E).mpr (he ▸ hT))
  obtain ⟨v, _, hv⟩ := SetLike.exists_of_lt hn.lt_top
  refine ⟨v, fun he => hv (he.symm ▸ T.zero_mem), fun U hu => ?_⟩
  have hs : score E U ≤ score E (⊤ : Submodule K V) := by
    by_contra! hU
    have hm : Maximizes E U := by
      intro X
      have := (bounded_iff E 1).mp h X
      omega
    exact hv (ht U hm hu)
  simpa using (score_le_iff E U 0).mp (by simpa using hs)

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem codim_comap (f : V →ₗ[K] W) (hf : Function.Surjective f) (U : Submodule K W) :
    finrank K V - finrank K (U.comap f) = finrank K W - finrank K U := by
  have hg : Function.Surjective (U.mkQ.comp f) := U.mkQ_surjective.comp hf
  have he := (U.mkQ.comp f).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, LinearMap.ker_comp, Submodule.ker_mkQ] at he
  have := U.finrank_quotient_add_finrank
  omega

/-- Any surjection killing the chosen vector has deficiency-zero image. -/
theorem bounded_of_killed {E : ι → V} {v : V}
    (hv : ∀ U : Submodule K V, v ∈ U → 2 * (finrank K V - finrank K U) ≤ outside E U)
    (f : V →ₗ[K] W) (hf : Function.Surjective f) (hz : f v = 0) :
    Bounded K (f ∘ E) 0 := by
  intro U
  have h := hv (U.comap f) (by rw [Submodule.mem_comap, hz]; exact U.zero_mem)
  rw [codim_comap f hf] at h
  rw [Nat.add_zero]
  exact h

#print axioms exists_direction
#print axioms bounded_of_killed

end AJT.Deficiency
