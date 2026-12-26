import Direct.TollPrice

/-! Expose and compose disjunctions on independent sets of coordinates. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
    {S : J → Finset I} {g : J → Fb I} {A : Finset J} {i j : J}

structure Independent (S : J → Finset I) (g : J → Fb I) : Prop where
  localize : ∀ i, sees (g i) (S i)
  separate : ∀ i j, i ≠ j → ∀ x ∈ S i, x ∉ S j

def unionBit (g : J → Fb I) (A : Finset J) : Fb I :=
  fun x => decide (∃ i ∈ A, g i x = true)

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
theorem union_true (g : J → Fb I) (A : Finset J) (x : Input I) :
    unionBit g A x = true ↔ ∃ i ∈ A, g i x = true := by
  simp [unionBit]

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
theorem Independent.outside (d : Independent S g) (no : i ∉ A) {j : J} (inside : j ∈ A)
    {x : I} (inJ : x ∈ S j) : x ∉ S i := by
  exact d.separate j i (by rintro rfl; exact no inside) _ inJ

theorem Independent.branch (d : Independent S g) (no : i ∉ A) :
    Apart (S i) (g i) (unionBit g A) (unionBit g (insert i A)) := by
  refine ⟨d.localize i,?_,?_⟩
  · intro x y agree
    apply Bool.eq_iff_iff.mpr
    rw [union_true,union_true]
    have eq : ∀ j ∈ A, g j x = g j y :=
      fun j hj => d.localize j _ _ fun k hk =>
        agree k (mem_sdiff.mpr ⟨mem_univ _,d.outside no hj hk⟩)
    exact ⟨fun ⟨j,hj,p⟩ => ⟨j,hj,(eq _ hj).symm.trans p⟩,
      fun ⟨j,hj,p⟩ => ⟨j,hj,(eq _ hj).trans p⟩⟩
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [union_true]

theorem Independent.product (d : Independent S g) (A : Finset J) :
    (∏ i ∈ A, U false (g i)) ≤ U false (unionBit g A) := by
  induction A using Finset.induction_on with
  | empty =>
    have eq : unionBit g ∅ = Crown.flat false := by funext; simp [unionBit,Crown.flat]
    simp [eq,U_flat]
  | @insert i A no ih =>
    rw [prod_insert no]
    exact (Nat.mul_le_mul_left _ ih).trans (d.branch no).bound

end Direct.Toll
