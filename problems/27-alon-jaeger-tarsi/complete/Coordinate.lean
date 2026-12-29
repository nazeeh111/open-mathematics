import Deficiency
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Coordinates adapted to a projection direction

After the chosen line is sent to the final coordinate axis, forgetting
that coordinate carries the deficiency-one family to deficiency zero.
-/

noncomputable section
namespace AJT.Graded

open Module
open scoped Classical

private theorem adapted {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {n : ℕ} (hW : finrank K W = n + 1) {v : W} (hv : v ≠ 0) :
    ∃ e : W ≃ₗ[K] (Fin (n+1) → K), ∀ j : Fin n, e v j.castSucc = 0 := by
  let b : W ≃ₗ[K] (Fin (n+1) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin, hW])
  let z : Fin (n+1) → K := fun i => if i = Fin.last n then 1 else 0
  have hz : z ≠ 0 := by
    intro h
    have := congrFun h (Fin.last n)
    simp [z] at this
  let S := Submodule.span K {b v}
  let T := Submodule.span K {z}
  have hs : finrank K S = 1 := finrank_span_singleton (show b v ≠ 0 by simpa using hv)
  have ht : finrank K T = 1 := finrank_span_singleton hz
  let f : S ≃ₗ[K] T := LinearEquiv.ofFinrankEq _ _ (hs.trans ht.symm)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  let x : S := ⟨b v, Submodule.mem_span_singleton_self _⟩
  have hy : g (b v) ∈ T := by
    change g x.val ∈ T
    rw [← hg x]
    exact (f x).property
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨b.trans g, fun j => ?_⟩
  change g (b v) j.castSucc = 0
  rw [← ha]
  simp [z]

local instance coordinatePrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem coordinate {J W : Type} [Fintype J] [AddCommGroup W] [Module (ZMod 5) W]
    [FiniteDimensional (ZMod 5) W] {n : ℕ} (hW : Module.finrank (ZMod 5) W = n+1) (E : J → W)
    (hE : ∀ U : Submodule (ZMod 5) W, 2 * (n+1 - Module.finrank (ZMod 5) U) ≤
      (Finset.univ.filter (fun i => E i ∉ U)).card + 1) :
    ∃ e : W ≃ₗ[ZMod 5] (Fin (n+1) → ZMod 5), ∀ U : Submodule (ZMod 5) (Fin n → ZMod 5),
      2 * (n - Module.finrank (ZMod 5) U) ≤
        (Finset.univ.filter (fun i => (fun j : Fin n => e (E i) j.castSucc) ∉ U)).card := by
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
  have hb : Deficiency.Bounded (ZMod 5) E 1 := by
    intro U
    rw [hW]
    exact hE U
  obtain ⟨v, hv, ht⟩ := Deficiency.exists_direction hb
  obtain ⟨e, he⟩ := adapted hW hv
  let f : W →ₗ[ZMod 5] (Fin n → ZMod 5) := {
    toFun := fun w j => e w j.castSucc
    map_add' := by intro x y; funext j; simp
    map_smul' := by intro a x; funext j; simp
  }
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨w, hw⟩ := e.surjective (Fin.snoc (α := fun _ => ZMod 5) x 0)
    refine ⟨w, ?_⟩
    funext j
    change e w j.castSucc = x j
    rw [hw, Fin.snoc_castSucc]
  refine ⟨e, fun U => ?_⟩
  have h := Deficiency.bounded_of_killed ht f hf (funext he) U
  rw [finrank_pi, Fintype.card_fin, Nat.add_zero] at h
  exact h

#print axioms coordinate

end AJT.Graded
