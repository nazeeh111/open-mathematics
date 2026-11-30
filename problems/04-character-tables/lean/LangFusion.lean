import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! A finite-group Lang map and the normal-closure consequence of fusion. -/

namespace CharacterTables.LangFusion

variable {G : Type*} [Group G]

/-- Right conjugation by `n`. -/
abbrev rightConj (n : G) : G ≃* G := MulAut.conj n⁻¹

@[simp] theorem rightConj_apply (n x : G) : rightConj n x = n⁻¹ * x * n := by
  simp [MulAut.conj_apply]

private theorem rightConj_comp (a b x : G) :
    rightConj b (rightConj a x) = rightConj (a * b) x := by
  simp only [rightConj_apply, mul_inv_rev, mul_assoc]

private theorem map_rightConj (f : G ≃* G) (n x : G) :
    f (rightConj n x) = rightConj (f n) (f x) := by
  simp

/-- Reversing the orientation of Mathlib's fixed-point-free commutator
map gives injectivity of the Lang map in right conjugation convention. -/
theorem lang_injective {c : G ≃* G} (fixed : MonoidHom.FixedPointFree c) :
    Function.Injective (fun n : G => c n * n⁻¹) := by
  intro x y h
  apply fixed.commutatorMap_injective
  apply inv_injective
  simpa [MonoidHom.commutatorMap, div_eq_mul_inv] using h

theorem lang_surjective [Finite G] {c : G ≃* G} (fixed : MonoidHom.FixedPointFree c) :
    Function.Surjective (fun n : G => c n * n⁻¹) :=
  Finite.surjective_of_injective (lang_injective fixed)

/-- To obtain independent conjugates that commute, it suffices to realize
each conjugate of `u` by an automorphism commuting with `c`. -/
theorem conjugates_commute [Finite G] {c : G ≃* G} (fixed : MonoidHom.FixedPointFree c)
    {u : G} (base : Commute u (c u))
    (fusion : ∀ n : G, ∃ a : G ≃* G, Function.Commute a c ∧ a u = rightConj n u)
    (g h : G) : Commute (rightConj g u) (rightConj h (c u)) := by
  obtain ⟨n, hn⟩ := lang_surjective fixed (h * g⁻¹)
  change c n * n⁻¹ = h * g⁻¹ at hn
  obtain ⟨a, hc, ha⟩ := fusion n
  have paired : Commute (rightConj n u) (rightConj (c n) (c u)) := by
    have mapped : Commute (a u) (a (c u)) := base.map a.toMonoidHom
    rwa [hc u, ha, map_rightConj] at mapped
  have unpaired := paired.map (rightConj n⁻¹).toMonoidHom
  change Commute (rightConj n⁻¹ (rightConj n u))
    (rightConj n⁻¹ (rightConj (c n) (c u))) at unpaired
  rw [rightConj_comp, rightConj_comp, mul_inv_cancel, hn] at unpaired
  have hu : Commute u (rightConj (h * g⁻¹) (c u)) := by
    simpa using unpaired
  have result := hu.map (rightConj g).toMonoidHom
  change Commute (rightConj g u) (rightConj g (rightConj (h * g⁻¹) (c u))) at result
  rwa [rightConj_comp, inv_mul_cancel_right] at result

private theorem exists_rightConj {u x : G} (hx : x ∈ Group.conjugatesOfSet {u}) :
    ∃ n : G, rightConj n u = x := by
  obtain ⟨y, hy, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  have h : y = u := Set.mem_singleton_iff.mp hy
  subst y
  obtain ⟨n, hn⟩ := isConj_iff.mp hconj
  exact ⟨n⁻¹, by simpa using hn⟩

/-- The two normal closures centralize each other element by element. -/
theorem normalClosures_commute [Finite G] {c : G ≃* G} (fixed : MonoidHom.FixedPointFree c)
    {u : G} (base : Commute u (c u))
    (fusion : ∀ n : G, ∃ a : G ≃* G, Function.Commute a c ∧ a u = rightConj n u)
    {x y : G} (hx : x ∈ Subgroup.normalClosure {u})
    (hy : y ∈ Subgroup.normalClosure {c u}) : Commute x y := by
  let U := Group.conjugatesOfSet {u}
  let V := Group.conjugatesOfSet {c u}
  have first : Subgroup.closure U ≤ Subgroup.centralizer V := by
    apply (Subgroup.closure_le _).mpr
    intro p hp
    apply Subgroup.mem_centralizer_iff.mpr
    intro q hq
    obtain ⟨g, rfl⟩ := exists_rightConj hp
    obtain ⟨h, rfl⟩ := exists_rightConj hq
    exact (conjugates_commute fixed base fusion g h).symm.eq
  have second : Subgroup.closure V ≤ Subgroup.centralizer (Subgroup.closure U : Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro q hq
    apply Subgroup.mem_centralizer_iff.mpr
    intro p hp
    exact (Subgroup.mem_centralizer_iff.mp (first hp) q hq).symm
  exact Subgroup.mem_centralizer_iff.mp (second hy) x hx

#print axioms lang_surjective
#print axioms normalClosures_commute

end CharacterTables.LangFusion
