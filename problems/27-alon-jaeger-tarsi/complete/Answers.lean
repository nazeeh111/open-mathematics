import Original
import Consequences

/-!
# Direct statements, with the matrix and the vector in the original field

The first proof goes through the arbitrary-offset theorem, so the original
result can also be checked along that route. The second theorem is the
extra exclusion over an arbitrary model of the five-element field.
-/

namespace NowhereZero

theorem answer (F : Type*) [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A) :
    ∃ x : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) :=
  zero_offsets F hq n A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

/-- Zero offsets give simultaneous nowhere-zero coordinates even after
one proper affine hyperplane is removed. -/
theorem five_extra (F : Type*) [Field F] [Fintype F] (hq : Fintype.card F = 5)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det)
    (a b v : Fin n → F) (hv : v ≠ 0) (c : F) :
    ∃ x : Fin n → F, (∀ i, x i ≠ a i) ∧ (∀ i, A.mulVec x i ≠ b i) ∧
      ∑ i, v i * x i ≠ c := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e : ZMod 5 ≃+* F := primeEquiv hq
  have hn : e.symm ∘ v ≠ 0 := by
    intro he
    apply hv
    ext i
    exact e.symm.injective (by simpa using congrFun he i)
  obtain ⟨x,hx,hy,hz⟩ := AJT.Graded.matrix_avoid_extra (A.map e.symm) (mapUnit e A hA)
    (e.symm ∘ a) (e.symm ∘ b) (e.symm ∘ v) hn (e.symm c)
  have h := transport e A a b x hx hy
  exact ⟨e ∘ x, h.1, h.2, transport_extra e v x c hz⟩

#print axioms answer
#print axioms five_extra
#print axioms AJT.theorem_ajt_all
#print axioms AJT.mm
#print axioms AJT.mF

end NowhereZero
