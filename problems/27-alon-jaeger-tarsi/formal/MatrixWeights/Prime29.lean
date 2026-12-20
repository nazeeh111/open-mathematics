import MatrixWeights.BlockFrame
import MatrixWeights.Data29

/-!
# Affine and homogeneous Alon–Jaeger–Tarsi over the field with 29 elements
-/

namespace AJT.Weights.P29

instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem system : Nonempty (Frame (ZMod 29) (Slots 0 8) (Fin 3)) :=
  block_frame G (q := den) (a := base) (c := center) (e := error) (h := 14)
    (by decide) (by decide) (by decide) rfl leftSign rightSign
    (by decide) (by decide) (by decide) (by decide) bounds dual_ok table checked

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem affine (M : Matrix ι ι (ZMod 29)) (hm : IsUnit M) (a b : ι → ZMod 29) :
    ∃ x : ι → ZMod 29, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i) := by
  obtain ⟨f⟩ := system
  haveI : Nonempty (Slots 0 8) := ⟨.inr (.inl 0)⟩
  exact f.matrix (by
    simp only [Slots, ZMod.card, Fintype.card_sum, Fintype.card_fin]
    decide) M hm a b

theorem nowhere_zero (M : Matrix ι ι (ZMod 29)) (hm : IsUnit M) :
    ∃ x : ι → ZMod 29, (∀ i, x i ≠ 0) ∧ (∀ i, M.mulVec x i ≠ 0) :=
  affine M hm 0 0

#print axioms system
#print axioms affine
#print axioms nowhere_zero

end AJT.Weights.P29
