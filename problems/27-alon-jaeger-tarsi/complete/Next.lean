import Blocks

/-!
# Attainment of both second values in Table 1

In each dimension a single matrix and pair of forbidden vectors attain
the two second values, before and after a specified deletion. Exclusion
of the intermediate values is proved in the paper, independently of
these computations.
-/

noncomputable section
namespace AJT.Blocks
open Matrix
attribute [local instance] AJT.WangYang.primeFive
private abbrev Five := ZMod 5

theorem next_one : Attains 1 4 3 := by
  let A : Matrix (Fin 1) (Fin 1) Five := 1
  refine ⟨Fin 1, inferInstance, inferInstance, A, 0, 0, 1, 1,
    Fintype.card_fin _, by simp [A], one_ne_zero, ?_, ?_⟩
  · change Nat.card {x : Fin 1 → Five // (∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i ≠ 0} = 4
    rw [Nat.card_eq_fintype_card]
    dsimp only [A]
    decide +kernel
  · change Nat.card {x : Fin 1 → Five // ((∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i ≠ 0) ∧
      ∑ i, (1 : Five) * x i ≠ 1} = 3
    rw [Nat.card_eq_fintype_card]
    dsimp only [A]
    decide +kernel

theorem next_two : Attains 2 9 6 := by
  let A : Matrix (Fin 2) (Fin 2) Five := 1
  let v : Fin 2 → Five := ![0, 1]
  refine ⟨Fin 2, inferInstance, inferInstance, A, 0, 1, v, 2, Fintype.card_fin _,
    by simp [A], ?_, ?_, ?_⟩
  · intro h
    exact (by decide : (1 : Five) ≠ 0) (congrFun h 1)
  · change Nat.card {x : Fin 2 → Five // (∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i ≠ 1} = 9
    rw [Nat.card_eq_fintype_card]
    dsimp only [A]
    decide +kernel
  · change Nat.card {x : Fin 2 → Five // ((∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i ≠ 1) ∧
      ∑ i, v i * x i ≠ 2} = 6
    rw [Nat.card_eq_fintype_card]
    dsimp only [A,v]
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem next_three : Attains 3 25 13 := by
  let A : Matrix (Fin 3) (Fin 3) Five := !![1, 1, 0; 1, -1, 0; 2, 1, 1]
  let b : Fin 3 → Five := ![0, 0, 1]
  let v : Fin 3 → Five := ![2, 1, 0]
  refine ⟨Fin 3, inferInstance, inferInstance, A, 0, b, v, 0, Fintype.card_fin _, ?_, ?_, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero, det_fin_three]
    dsimp only [A]
    decide +kernel
  · intro h
    exact (by decide : (1 : Five) ≠ 0) (congrFun h 1)
  · change Nat.card {x : Fin 3 → Five // (∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i ≠ b i} = 25
    rw [Nat.card_eq_fintype_card]
    dsimp only [A,b]
    decide +kernel
  · change Nat.card {x : Fin 3 → Five // ((∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i ≠ b i) ∧
      ∑ i, v i * x i ≠ 0} = 13
    rw [Nat.card_eq_fintype_card]
    dsimp only [A,b,v]
    decide +kernel

theorem next_table :
    Attains 1 4 3 ∧ Attains 2 9 6 ∧ Attains 3 25 13 ∧ Attains 4 72 36 ∧
    Attains 5 200 100 ∧ Attains 6 576 288 ∧ Attains 7 1600 800 ∧ Attains 8 4608 2304 :=
  ⟨next_one, next_two, next_three, combine pair next_two, combine pair next_three,
    combine (even 1) next_two, combine (even 1) next_three, combine (even 2) next_two⟩

#print axioms next_one
#print axioms next_two
#print axioms next_three
#print axioms next_table

end AJT.Blocks
end
