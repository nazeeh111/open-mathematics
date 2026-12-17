import MatrixWeights.BlockFrame
import MatrixWeights.Data31

/-!
# Affine and homogeneous Alon–Jaeger–Tarsi over the field with 31 elements
-/

namespace AJT.Weights.P31

instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem system : Nonempty (Frame (ZMod 31) (Slots 11 0) (Fin 2)) :=
  block_frame G (q := den) (a := base) (c := center) (e := error) (h := 15)
    (by decide) (by decide) (by decide) rfl leftSign rightSign
    (by decide) (by decide) (by decide) (by decide) bounds dual_ok table checked

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem affine (M : Matrix ι ι (ZMod 31)) (hm : IsUnit M) (a b : ι → ZMod 31) :
    ∃ x : ι → ZMod 31, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i) := by
  obtain ⟨f⟩ := system
  haveI : Nonempty (Slots 11 0) := ⟨.inl 0⟩
  exact f.matrix (by
    simp only [Slots, ZMod.card, Fintype.card_sum, Fintype.card_fin]
    decide) M hm a b

theorem nowhere_zero (M : Matrix ι ι (ZMod 31)) (hm : IsUnit M) :
    ∃ x : ι → ZMod 31, (∀ i, x i ≠ 0) ∧ (∀ i, M.mulVec x i ≠ 0) :=
  affine M hm 0 0

#print axioms system
#print axioms affine
#print axioms nowhere_zero

end AJT.Weights.P31
