import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transport the avoidance conditions through a field isomorphism

A coordinatewise map preserves every forbidden-value test, including
the extra equation. These lemmas keep the original matrix in the conclusion.
-/

namespace NowhereZero
open Matrix

variable {F K I : Type*} [Field F] [Field K] [Fintype I]

/-- Identify a field of prime order with its prime subfield. -/
noncomputable def primeEquiv [Fintype F] {p : ℕ} [Fact p.Prime]
    (h : Fintype.card F = p) : ZMod p ≃+* F := by
  letI : CharP F p := charP_of_card_eq_prime h
  let f := ZMod.castHom (dvd_refl p) F
  exact RingEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by rw [ZMod.card, h]⟩)

theorem mapUnit [DecidableEq I] (e : K ≃+* F) (A : Matrix I I F) (hA : IsUnit A.det) :
    IsUnit (A.map e.symm).det := by
  have h : e.symm A.det = (A.map e.symm).det := e.symm.toRingHom.map_det A
  rw [← h]
  exact hA.map e.symm.toRingHom

theorem transport (e : K ≃+* F) (A : Matrix I I F) (a b : I → F) (x : I → K)
    (ha : ∀ i, x i ≠ e.symm (a i))
    (hb : ∀ i, (A.map e.symm).mulVec x i ≠ e.symm (b i)) :
    (∀ i, (e ∘ x) i ≠ a i) ∧ (∀ i, A.mulVec (e ∘ x) i ≠ b i) := by
  constructor
  · intro i h
    exact ha i (e.injective (by simpa using h))
  · intro i h
    apply hb i
    apply e.injective
    simpa [mulVec, dotProduct] using h

theorem transport_extra (e : K ≃+* F) (v : I → F) (x : I → K) (c : F)
    (h : ∑ i, e.symm (v i) * x i ≠ e.symm c) :
    ∑ i, v i * (e ∘ x) i ≠ c := by
  intro he
  apply h
  apply e.injective
  simpa using he

#print axioms primeEquiv
#print axioms mapUnit
#print axioms transport
#print axioms transport_extra

end NowhereZero
