import MatrixWeights.BlockFrame
import MatrixWeights.Data23

/-!
# Affine and homogeneous Alon–Jaeger–Tarsi over the field with 23 elements
-/

namespace AJT.Weights.P23

instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem system : Nonempty (Frame (ZMod 23) (Slots 2 6) (Fin 3)) :=
  block_frame G (q := den) (a := base) (c := center) (e := error) (h := 11)
    (by decide) (by decide) (by decide) rfl leftSign rightSign
    (by decide) (by decide) (by decide) (by decide) bounds dual_ok table checked

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem affine (M : Matrix ι ι (ZMod 23)) (hm : IsUnit M) (a b : ι → ZMod 23) :
    ∃ x : ι → ZMod 23, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i) := by
  obtain ⟨f⟩ := system
  haveI : Nonempty (Slots 2 6) := ⟨.inl 0⟩
  exact f.matrix (by
    simp only [Slots, ZMod.card, Fintype.card_sum, Fintype.card_fin]
    decide) M hm a b

theorem nowhere_zero (M : Matrix ι ι (ZMod 23)) (hm : IsUnit M) :
    ∃ x : ι → ZMod 23, (∀ i, x i ≠ 0) ∧ (∀ i, M.mulVec x i ≠ 0) :=
  affine M hm 0 0

#print axioms system
#print axioms affine
#print axioms nowhere_zero

end AJT.Weights.P23
