import Direct.Grid

/-! Tensor values on arbitrary lines, including lines off the data
grid. The axis identity gives a local characterization of the image. -/

open Finset Polynomial Direct.Coding Direct.Coding.Grid
open scoped BigOperators Classical
noncomputable section

namespace Direct.Tensor

set_option maxHeartbeats 1000000
variable {F : Type} [Field F] {r b d : ℕ}
  (node : Fin r ↪ F) (e : F ≃+ Word b)

def pencil (u w : Fin d → F) (t : F) := fun i => u i + w i*t

theorem through (x : Cells r d → Word b) (u w : Fin d → F) :
    ∃ g : F[X], g.natDegree ≤ d*r ∧
      ∀ t : F, g.eval t = value node e x (pencil u w t) := by
  let g := ∑ i : Cells r d, C (e.symm (x i)) *
    ∏ j : Fin d, (Lagrange.basis univ node (i j)).comp (C (u j) + C (w j)*X)
  refine ⟨g,?_,fun _ => by
    simp only [g,value,pencil,eval_finset_sum,eval_mul,eval_C,eval_prod,eval_comp,eval_add,eval_X]⟩
  unfold g
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  apply LE.le.trans _ (show (∑ _j : Fin d, r) ≤ d*r by simp)
  apply sum_le_sum
  intro j _
  have linear : (C (u j) + C (w j)*X).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    exact natDegree_mul_le.trans (by simp)
  apply natDegree_comp_le.trans
  rw [Lagrange.natDegree_basis node.injective.injOn (mem_univ _),card_univ,Fintype.card_fin]
  exact (Nat.mul_le_mul (Nat.sub_le r 1) linear).trans_eq (mul_one _)

theorem symbol [Fintype F] (room : 2*(d*r+1) ≤ Fintype.card F)
    (u : Fin d → F) (Z : Finset (Fin d → F)) (few : 16*Z.card ≤ Fintype.card (Fin d → F)) :
    ∃ U : Finset (Fin d → F), U.card ≤ Fintype.card F ∧ (∀ p ∈ U, p ∉ Z) ∧
      ∀ x : Cells r d → Word b, (∀ p ∈ U, encode node e x p = 0) → encode node e x u = 0 := by
  have inj : ∀ t : F, t ≠ 0 → Function.Injective (fun w => pencil u w t) := by
    intro t nz v w eq
    funext j
    exact mul_right_cancel₀ nz (add_left_cancel (congrFun eq j))
  obtain ⟨w,T,long,clean⟩ := good_direction (pencil u) inj Z few room
  refine ⟨T.image (pencil u w),card_image_le.trans (card_le_univ T),?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact clean _ ht
  intro x vanish
  obtain ⟨g,small,ok⟩ := through node e x u w
  have deg : g.degree < T.card :=
    lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (small.trans_lt long))
  have zero : g = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T deg
    intro t ht
    rw [ok]
    apply e.injective
    rw [map_zero]
    exact vanish _ (mem_image_of_mem _ ht)
  have evaluation := ok 0
  rw [zero,eval_zero,show pencil u w 0 = u by funext j; simp [pencil]] at evaluation
  exact (congrArg e evaluation.symm).trans (map_zero e)

theorem axis (x : Cells r d → Word b) (p : Fin d → F) (j : Fin d) :
    value node e x p =
      ∑ a, value node e x (Function.update p j (node a)) *
        (Lagrange.basis univ node a).eval (p j) := by
  unfold value
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin r)))]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_eq_single (i j)]
  · let f := fun (p : Fin d → F) (u : Fin d) =>
      (Lagrange.basis univ node (i u)).eval (p u)
    let q := Function.update p j (node (i j))
    have rest : (∏ u ∈ univ.erase j, f q u) = ∏ u ∈ univ.erase j, f p u := by
      refine prod_congr rfl fun u hu => ?_
      simp [f,q,(mem_erase.mp hu).1]
    have diagonal : f q j = 1 := by
      simp only [f,q,Function.update_self]
      exact Lagrange.eval_basis_self node.injective.injOn (mem_univ _)
    change e.symm (x i) * (∏ u, f p u) = e.symm (x i) * (∏ u, f q u) * f p j
    rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (f q) (mem_univ j),
      diagonal,rest]
    ring
  · intro a _ ne
    have off : (Lagrange.basis univ node (i j)).eval
        (Function.update p j (node a) j) = 0 := by
      rw [Function.update_self]
      exact Lagrange.eval_basis_of_ne ne.symm (mem_univ _)
    have eq : (∏ l, (Lagrange.basis univ node (i l)).eval
        (Function.update p j (node a) l)) = 0 := by
      apply prod_eq_zero (mem_univ j)
      exact off
    rw [eq,mul_zero,zero_mul]
  simp

end Direct.Tensor
