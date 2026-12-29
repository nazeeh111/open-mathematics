import DualCount
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Passing from an arbitrary list to its relations

Let M and E have the same labels, with every evaluation on M a relation
on E. For a subspace U of the ambient space of E, let D index the labels
of E outside U. The functionals vanishing on U inject into relations on
the restriction of M to D, provided E spans. This gives

    codim U + rank (M restricted to D) ≤ |D|.

Thus a bound on the surplus of M bounds the deficiency of E. When the
two lists span and their ranks sum to the number of labels, the bounds
are equivalent. Zero and repeated columns retain their own indices.
-/

noncomputable section
namespace AJT.DualCount

open Finset Module

section Lists

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def inside [Fintype ι] (M : ι → V) (S : Submodule K V) : ℕ := by
  classical
  exact (univ.filter (fun i => M i ∈ S)).card

variable (K) in
/-- At most twice the dimension plus k labels belong to any subspace. -/
def SurplusLE [Fintype ι] (M : ι → V) (k : ℕ) : Prop :=
  ∀ S : Submodule K V, inside M S ≤ 2 * finrank K S + k

/-- The span of the M-labels at precisely the positions where E misses U. -/
def supportSpan (M : ι → V) (E : ι → W) (U : Submodule K W) : Submodule K V :=
  Submodule.span K (Set.range fun i : {i // E i ∉ U} => M i)

theorem mem_supportSpan (M : ι → V) (E : ι → W) (U : Submodule K W)
    {i : ι} (hi : E i ∉ U) : M i ∈ supportSpan M E U :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

variable [Fintype ι]

theorem inside_add_outside (M : ι → V) (S : Submodule K V) :
    inside M S + outside M S = Fintype.card ι := by
  classical
  exact card_filter_add_card_filter_not (s := univ) (fun i => M i ∈ S)

theorem outside_le_inside (M : ι → V) (E : ι → W) (U : Submodule K W) :
    outside E U ≤ inside M (supportSpan M E U) := by
  classical
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ i, mem_supportSpan M E U (mem_filter.mp hi).2⟩

variable (K) in
/-- Evaluations on M are linear relations among the columns of E. -/
def Orthogonal (M : ι → V) (E : ι → W) : Prop :=
  ∀ f : Dual K V, ∑ i, f (M i) • E i = 0

theorem Orthogonal.symm {M : ι → V} {E : ι → W} (h : Orthogonal K M E) :
    Orthogonal K E M := by
  intro g
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, map_zero] using congrArg g (h f)

section Estimate

variable [FiniteDimensional K W]

/-- The annihilator of U yields independent relations supported on the
outside labels. Both dimensions are actual finranks over the base field. -/
theorem rank_estimate (M : ι → V) (E : ι → W) (h : Orthogonal K M E)
    (hE : Submodule.span K (Set.range E) = ⊤) (U : Submodule K W) :
    (finrank K W - finrank K U) + finrank K (supportSpan M E U) ≤ outside E U := by
  classical
  let D := {i // E i ∉ U}
  let F := Fintype.linearCombination K (fun i : D => M i)
  let G : U.dualAnnihilator →ₗ[K] (D → K) :=
    { toFun := fun f i => f.val (E i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective G := by
    intro f g he
    apply Subtype.ext
    apply LinearMap.ext_on_range hE
    intro i
    by_cases hi : E i ∈ U
    · rw [(Submodule.mem_dualAnnihilator _).mp f.property _ hi,
        (Submodule.mem_dualAnnihilator _).mp g.property _ hi]
    · exact congrFun he ⟨i, hi⟩
  have sub : LinearMap.range G ≤ LinearMap.ker F := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    let w : ι → V := fun i => f.val (E i) • M i
    calc
      ∑ i : D, w i = ∑ i ∈ univ.filter (fun i => E i ∉ U), w i :=
        (sum_subtype _ (fun i => by simp) w).symm
      _ = ∑ i, w i := by
        apply Fintype.sum_subset
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _, fun hu => hi ?_⟩
        change f.val (E i) • M i = 0
        rw [(Submodule.mem_dualAnnihilator _).mp f.property _ hu, zero_smul]
      _ = 0 := h.symm f.val
  have bound := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at bound
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have rank := F.finrank_range_add_finrank_ker
  have hc : Fintype.card D = outside E U := Fintype.card_subtype (fun i => E i ∉ U)
  have hr : LinearMap.range F = supportSpan M E U := Fintype.range_linearCombination K _
  rw [hr, finrank_pi, hc] at rank
  omega

/-- Every surplus bound for M is a deficiency bound for its relations. -/
theorem deficiency_of_surplus (M : ι → V) (E : ι → W) (h : Orthogonal K M E)
    (hE : Submodule.span K (Set.range E) = ⊤) {k : ℕ} (hM : SurplusLE K M k)
    (U : Submodule K W) : 2 * (finrank K W - finrank K U) ≤ outside E U + k := by
  have hr := rank_estimate M E h hE U
  have hc := (outside_le_inside M E U).trans (hM _)
  omega

variable [FiniteDimensional K V]

/-- Nonzero original entries preclude a single missing relation label. -/
theorem two_outside_of_nonzero (M : ι → V) (E : ι → W) (h : Orthogonal K M E)
    (hE : Submodule.span K (Set.range E) = ⊤) (hn : ∀ i, M i ≠ 0)
    (U : Submodule K W) (hU : U ≠ ⊤) : 2 ≤ outside E U := by
  classical
  have hr := rank_estimate M E h hE U
  have hu := Submodule.finrank_lt hU
  have hp : 0 < outside E U := by omega
  obtain ⟨i, hi⟩ := card_pos.mp hp
  have hs : 1 ≤ finrank K (supportSpan M E U) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro hs
    have hi' := mem_supportSpan M E U (mem_filter.mp hi).2
    rw [hs, Submodule.mem_bot] at hi'
    exact hn i hi'
  omega

/-- For a full set of relations the optimal surplus and deficiency agree. -/
theorem surplus_iff_deficiency (M : ι → V) (E : ι → W) (h : Orthogonal K M E)
    (hM : Submodule.span K (Set.range M) = ⊤)
    (hE : Submodule.span K (Set.range E) = ⊤)
    (hd : finrank K V + finrank K W = Fintype.card ι) (k : ℕ) :
    SurplusLE K M k ↔ ∀ U : Submodule K W,
      2 * (finrank K W - finrank K U) ≤ outside E U + k := by
  refine ⟨deficiency_of_surplus M E h hE, ?_⟩
  intro hb S
  have hr := rank_estimate E M h.symm hM S
  have hc := outside_le_inside E M S
  have hm := inside_add_outside M S
  have he := inside_add_outside E (supportSpan E M S)
  have hb' := hb (supportSpan E M S)
  omega

end Estimate

end Lists

section Evaluation

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable (K) in
/-- The map taking a linear functional to its values on all labels. -/
def evaluation (M : ι → V) : Dual K V →ₗ[K] (ι → K) where
  toFun f i := f (M i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K) in
/-- Its range is the evaluation space C. -/
def evalSpace (M : ι → V) : Submodule K (ι → K) :=
  LinearMap.range (evaluation K M)

theorem evalSpace_finrank [FiniteDimensional K V] (M : ι → V)
    (hM : Submodule.span K (Set.range M) = ⊤) :
    finrank K (evalSpace K M) = finrank K V := by
  have hi : Function.Injective (evaluation K M) :=
    fun _ _ he => LinearMap.ext_on_range hM (fun i => congrFun he i)
  exact (LinearMap.finrank_range_of_inj hi).trans Subspace.dual_finrank_eq

variable [DecidableEq ι]

/-- Columns of a linear map on the label space. -/
def images (B : (ι → K) →ₗ[K] W) (i : ι) : W :=
  B (Pi.single i 1)

variable [Fintype ι]

private theorem expand_single (x : ι → K) : ∑ i, x i • (Pi.single i 1 : ι → K) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]

theorem images_sum (B : (ι → K) →ₗ[K] W) (x : ι → K) :
    ∑ i, x i • images B i = B x := by
  simpa only [map_sum, map_smul, images] using congrArg B (expand_single x)

theorem images_span (B : (ι → K) →ₗ[K] W) (hs : Function.Surjective B) :
    Submodule.span K (Set.range (images B)) = ⊤ := by
  rw [← Fintype.range_linearCombination, LinearMap.range_eq_top]
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨x, (Fintype.linearCombination_apply _ _ _).trans (images_sum B x)⟩

theorem images_orthogonal (M : ι → V) (B : (ι → K) →ₗ[K] W)
    (hk : evalSpace K M ≤ LinearMap.ker B) : Orthogonal K M (images B) := by
  intro f
  rw [images_sum]
  exact hk (show evaluation K M f ∈ evalSpace K M from ⟨f, rfl⟩)

/-- Every surjection killing the evaluations gives both density tests. -/
theorem image_bounds [FiniteDimensional K V] [FiniteDimensional K W]
    (M : ι → V) (B : (ι → K) →ₗ[K] W) (hs : Function.Surjective B)
    (hk : evalSpace K M ≤ LinearMap.ker B) (hn : ∀ i, M i ≠ 0)
    {k : ℕ} (hd : SurplusLE K M k) (U : Submodule K W) :
    2 * (finrank K W - finrank K U) ≤ outside (images B) U + k ∧
      (U ≠ ⊤ → 2 ≤ outside (images B) U) := by
  have h := images_orthogonal M B hk
  have he := images_span B hs
  exact ⟨deficiency_of_surplus _ _ h he hd U, two_outside_of_nonzero _ _ h he hn U⟩

/-- Taking the quotient by the evaluation space supplies the required
surjection without any choice of matrix or basis. -/
theorem quotient_bounds [FiniteDimensional K V] (M : ι → V) (hn : ∀ i, M i ≠ 0)
    {k : ℕ} (hd : SurplusLE K M k)
    (U : Submodule K ((ι → K) ⧸ evalSpace K M)) :
    2 * (finrank K ((ι → K) ⧸ evalSpace K M) - finrank K U) ≤
      outside (images (evalSpace K M).mkQ) U + k ∧
      (U ≠ ⊤ → 2 ≤ outside (images (evalSpace K M).mkQ) U) := by
  apply image_bounds M _ (Submodule.mkQ_surjective _) _ hn hd
  rw [Submodule.ker_mkQ]

/-- With exactly the evaluation space as kernel, the two bounds are equivalent. -/
theorem image_surplus_iff [FiniteDimensional K V] [FiniteDimensional K W]
    (M : ι → V) (hM : Submodule.span K (Set.range M) = ⊤)
    (B : (ι → K) →ₗ[K] W) (hs : Function.Surjective B)
    (hk : evalSpace K M = LinearMap.ker B) (k : ℕ) :
    SurplusLE K M k ↔ ∀ U : Submodule K W,
      2 * (finrank K W - finrank K U) ≤ outside (images B) U + k := by
  apply surplus_iff_deficiency M _ (images_orthogonal M B hk.le) hM (images_span B hs)
  have hr := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, ← hk, evalSpace_finrank M hM,
    finrank_pi] at hr
  exact (add_comm _ _).trans hr

end Evaluation

section Graph

variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The input coordinate forms followed by the given row forms. -/
def primal (A : I → J → K) : J ⊕ I → J → K :=
  Sum.elim (fun j => Pi.single j 1) A

omit [DecidableEq I] [Fintype I] in
theorem primal_span (A : I → J → K) :
    Submodule.span K (Set.range (primal A)) = ⊤ := by
  apply top_unique
  intro x _
  rw [← expand_single x]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨.inl j, rfl⟩))

omit [DecidableEq J] [Fintype J] in
theorem columns_span (A : I → J → K) :
    Submodule.span K (Set.range (columns A)) = ⊤ := by
  apply top_unique
  intro x _
  rw [← expand_single x]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  refine Submodule.subset_span ⟨.inr i, ?_⟩
  funext j
  simp [columns, Pi.single_apply, eq_comm]

theorem primal_orthogonal (A : I → J → K) :
    Orthogonal K (primal A) (columns A) := by
  intro f
  funext i
  rw [Fintype.sum_sum_type]
  have hf : ∑ j, A i j * f (Pi.single j 1) = f (A i) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f (expand_single (A i))
  simp [sum_apply, primal, columns, smul_eq_mul, mul_comm,
    Finset.sum_neg_distrib, hf]

/-- In graph coordinates the surplus test is equivalent to the deficiency
test, without any hypothesis on the row or column rank of A. -/
theorem graph_surplus_iff (A : I → J → K) (k : ℕ) :
    SurplusLE K (primal A) k ↔ ∀ U : Submodule K (I → K),
      2 * (finrank K (I → K) - finrank K U) ≤ outside (columns A) U + k := by
  apply surplus_iff_deficiency _ _ (primal_orthogonal A) (primal_span A) (columns_span A)
  rw [finrank_pi, finrank_pi, Fintype.card_sum]

/-- Appending one nonzero row to the two bases realizes the surplus-one case. -/
theorem extra_surplus (A : Matrix I I K) (hA : IsUnit A) (L : I → K) (hL : L ≠ 0) :
    SurplusLE K (primal (extra A L)) 1 :=
  (graph_surplus_iff _ _).mpr fun U => (extra_bounds A hA L hL U).1

/-- The extra-row configuration reaches deficiency one at the zero subspace. -/
theorem extra_attains (A : Matrix I I K) (hA : IsUnit A) (L : I → K) :
    2 * finrank K (Option I → K) = outside (columns (extra A L)) (⊥ : Submodule K _) + 1 := by
  classical
  have hc : outside (columns (extra A L)) (⊥ : Submodule K _) =
      Fintype.card (I ⊕ Option I) := by
    unfold outside
    rw [filter_true_of_mem, card_univ]
    intro j _
    simpa only [Submodule.mem_bot] using extra_nonzero A hA L j
  rw [hc, finrank_pi, Fintype.card_sum, Fintype.card_option]
  omega

end Graph

#print axioms rank_estimate
#print axioms deficiency_of_surplus
#print axioms two_outside_of_nonzero
#print axioms surplus_iff_deficiency
#print axioms image_bounds
#print axioms quotient_bounds
#print axioms image_surplus_iff
#print axioms graph_surplus_iff
#print axioms extra_surplus
#print axioms extra_attains

end AJT.DualCount
end
