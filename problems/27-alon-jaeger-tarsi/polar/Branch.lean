import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The radical branching rule in arbitrary finite dimension.
The space V is the current ambient space after all row constraints.
S is any possible solution subspace inside it.
-/
namespace AJT.Polar
open Module LinearMap
variable {K V W Z : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

theorem map_nullity (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K (S.map f) + finrank K (S ⊓ ker f : Submodule K V) = finrank K S := by
  have h : (ker (f.domRestrict S)).map S.subtype = S ⊓ ker f := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property, hu⟩
    · rintro ⟨hs, hf⟩
      exact ⟨⟨x, hs⟩, hf, rfl⟩
  rw [← h, Submodule.finrank_map_subtype_eq, ← LinearMap.range_domRestrict]
  exact (f.domRestrict S).finrank_range_add_finrank_ker

omit [FiniteDimensional K V] in
/-- Applied to the two factors of a symmetric tensor flattening. -/
theorem product_rank [FiniteDimensional K W] (f : V →ₗ[K] W) (g : W →ₗ[K] Z) :
    finrank K (range f) + finrank K (range g) ≤
      finrank K (range (g.comp f)) + finrank K W := by
  rw [LinearMap.range_comp]
  have h := map_nullity g (range f)
  have h' := Submodule.finrank_mono (show range f ⊓ ker g ≤ ker g from inf_le_right)
  have h'' := g.finrank_range_add_finrank_ker
  omega

/-- Rank-nullity for restriction of functionals to T. -/
theorem annDim (T : Submodule K V) :
    finrank K T + finrank K T.dualAnnihilator = finrank K V := by
  classical
  obtain ⟨p,hp⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  have top : range T.dualRestrict = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro f
    refine ⟨f.comp p, ?_⟩
    apply LinearMap.ext
    intro x
    exact congrArg f (DFunLike.congr_fun hp x)
  have eqV : finrank K (Module.Dual K V) = finrank K V :=
    (Basis.ofVectorSpace K V).toDualEquiv.symm.finrank_eq
  have eqT : finrank K (Module.Dual K T) = finrank K T :=
    (Basis.ofVectorSpace K T).toDualEquiv.symm.finrank_eq
  have eq := T.dualRestrict.finrank_range_add_finrank_ker
  rw [top, finrank_top, eqT, eqV] at eq
  exact eq

variable (B : V →ₗ[K] Module.Dual K V) (S : Submodule K V)

/-- Isotropic dimension bound after restoring the whole radical. -/
theorem enlarged_bound (symm : ∀ v w, B v w = B w v)
    (iso : ∀ v ∈ S, ∀ w ∈ S, B v w = 0) :
    2 * finrank K (S ⊔ ker B : Submodule K V) + finrank K (range B) ≤
      2 * finrank K V := by
  let T := S ⊔ ker B
  have sub : T.map B ≤ T.dualAnnihilator := by
    rintro _ ⟨v,hv,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
    rw [LinearMap.mem_ker] at hy hz
    rw [map_add B, hy, add_zero, map_add, iso x hx u hu, zero_add, symm x z, hz]
    rfl
  have dim := Submodule.finrank_mono sub
  have eq := annDim T
  have m := map_nullity B T
  rw [inf_eq_right.mpr (show ker B ≤ T from le_sup_right)] at m
  have b := B.finrank_range_add_finrank_ker
  change 2 * finrank K T + finrank K (range B) ≤ 2 * finrank K V
  omega

/-- Rank rejection, with the stronger restriction on the lost dimension
of the radical. The integer ceiling is (rank+1)/2. -/
theorem radical_bound (symm : ∀ v w, B v w = B w v)
    (iso : ∀ v ∈ S, ∀ w ∈ S, B v w = 0) :
    finrank K (ker B) - finrank K (S ⊓ ker B : Submodule K V) +
      (finrank K (range B) + 1)/2 ≤ finrank K V - finrank K S := by
  have ht := enlarged_bound B S symm iso
  have hi := Submodule.finrank_sup_add_finrank_inf_eq S (ker B)
  have he := Submodule.finrank_mono (show S ⊓ ker B ≤ ker B from inf_le_right)
  omega

/-- Any trial subspace of the indicated dimension inside the radical
contains a nonzero member of the proposed solution. -/
theorem hit (symm : ∀ v w, B v w = B w v)
    (iso : ∀ v ∈ S, ∀ w ∈ S, B v w = 0)
    (D : Submodule K V) (rad : D ≤ ker B)
    (large : finrank K V - finrank K S <
      finrank K D + (finrank K (range B)+1)/2) :
    ∃ v ∈ D, v ∈ S ∧ v ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have hd : Disjoint D (S ⊓ ker B) := by
    rw [Submodule.disjoint_def]
    intro x hx hsk
    apply Classical.byContradiction
    intro hn
    exact h ⟨x,hx,hsk.1,hn⟩
  have ht := radical_bound B S symm iso
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq D (S ⊓ ker B)
  rw [hd.eq_bot, finrank_bot] at hsup
  have hs := Submodule.finrank_mono
    (show D ⊔ (S ⊓ ker B) ≤ ker B from sup_le rad inf_le_right)
  omega

#print axioms map_nullity
#print axioms product_rank
#print axioms annDim
#print axioms enlarged_bound
#print axioms radical_bound
#print axioms hit
end AJT.Polar
