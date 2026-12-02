import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
Replay with Lean 4.19.0 and mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run `lake env lean /path/to/CliqueFlow.lean` in a project with the pinned
mathlib and the imported modules built.
-/

set_option autoImplicit false

namespace DegreeFourSlopes.CliqueFlow

abbrev Point (F : Type) := F × F

structure Values (F : Type) where
  redIn : F
  redOut : F
  blueIn : F
  blueOut : F

inductive Port
  | redIn | redOut | blueIn | blueOut

variable {F : Type} [Field F]

def Values.balanced (f : Values F) : Prop :=
  f.redOut + f.blueOut = f.redIn + f.blueIn

def Values.scale (f : Values F) : F := f.redOut - f.redIn

def Values.center (f : Values F) : Point F := (f.blueIn, f.redIn)

theorem blue_change (f : Values F) (h : f.balanced) :
    f.blueOut - f.blueIn = -f.scale := by
  change f.redOut + f.blueOut = f.redIn + f.blueIn at h
  unfold Values.scale
  linear_combination h

def template (a b c d : F) : Port → Point F
  | .redIn => (a, 0)
  | .redOut => (b, 1)
  | .blueIn => (0, c)
  | .blueOut => (-1, d)

def position (f : Values F) (a b c d : F) (p : Port) : Point F :=
  f.center + f.scale • template a b c d p

/-- Red ports lie on the horizontal lines of their circulation values;
blue ports lie on the corresponding vertical lines. -/
theorem port_coordinates (f : Values F) (a b c d : F) (h : f.balanced) :
    (position f a b c d .redIn).2 = f.redIn ∧
    (position f a b c d .redOut).2 = f.redOut ∧
    (position f a b c d .blueIn).1 = f.blueIn ∧
    (position f a b c d .blueOut).1 = f.blueOut := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change f.redIn + f.scale * 0 = f.redIn
    simp
  · change f.redIn + (f.redOut - f.redIn) * 1 = f.redOut
    simp
  · change f.blueIn + f.scale * 0 = f.blueIn
    simp
  · change f.blueIn + f.scale * (-1) = f.blueOut
    rw [mul_neg, mul_one, ← blue_change f h]
    abel

/-- Inside a clique, every displacement is a common scalar multiple of
the displacement of the two template ports. -/
theorem internal_displacement (f : Values F) (a b c d : F) (p q : Port) :
    position f a b c d p - position f a b c d q =
      f.scale • (template a b c d p - template a b c d q) := by
  simp only [position, smul_sub]
  abel

theorem position_injective (f : Values F) (a b c d : F)
    (hScale : f.scale ≠ 0) (hTemplate : Function.Injective (template a b c d)) :
    Function.Injective (position f a b c d) := by
  intro p q hpq
  apply hTemplate
  have h : f.scale • (template a b c d p - template a b c d q) = 0 := by
    rw [← internal_displacement f a b c d p q, hpq, sub_self]
  have hc := congrArg (fun x : Point F => f.scale⁻¹ • x) h
  exact sub_eq_zero.mp (by simpa [smul_smul, inv_mul_cancel₀ hScale] using hc)

section Genericity

variable [Infinite F] {V : Type} [AddCommGroup V] [Module F V]

/-- A finite family of linear constraints, each avoidable on its own,
can be avoided simultaneously over an infinite field. This applies with
the circulation space itself as V. -/
theorem exists_all_forms_ne_zero (forms : List (V →ₗ[F] F))
    (nontrivial : ∀ ℓ ∈ forms, ∃ x, ℓ x ≠ 0) :
    ∃ x, ∀ ℓ ∈ forms, ℓ x ≠ 0 := by
  classical
  induction forms with
  | nil => exact ⟨0, by simp⟩
  | cons ℓ forms ih =>
    obtain ⟨u, hu⟩ := ih (fun g hg => nontrivial g (List.mem_cons.mpr (Or.inr hg)))
    obtain ⟨v, hv⟩ := nontrivial ℓ (by simp)
    let forbidden := (ℓ :: forms).toFinset.image (fun g => -g u / g v)
    obtain ⟨t, ht⟩ := Infinite.exists_not_mem_finset forbidden
    refine ⟨u + t • v, ?_⟩
    intro g hg hZero
    have h : g u + t * g v = 0 := by
      simpa [map_add, map_smul, smul_eq_mul] using hZero
    by_cases hgV : g v = 0
    · rw [hgV, mul_zero, add_zero] at h
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact hv hgV
      · exact hu g hg' h
    · have htEq : t = -g u / g v := by
        apply (eq_div_iff hgV).2
        linear_combination h
      apply ht
      exact Finset.mem_image.mpr ⟨g, List.mem_toFinset.mpr hg, htEq.symm⟩

end Genericity

end DegreeFourSlopes.CliqueFlow

#print axioms DegreeFourSlopes.CliqueFlow.port_coordinates
#print axioms DegreeFourSlopes.CliqueFlow.internal_displacement
#print axioms DegreeFourSlopes.CliqueFlow.position_injective
#print axioms DegreeFourSlopes.CliqueFlow.exists_all_forms_ne_zero
